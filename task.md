# Unified Lean Compilation Script — Specification for Pantograph Developer

## Context

We use Pantograph to compile Lean 4 files and extract information about `sorry` goals. Currently our Python code creates a `PantographServer`, calls `load_sorry` to compile and extract goals, then runs a custom tactic on each goal to compute a hash. This requires maintaining a stateful REPL connection.

**Goal:** Add a single Pantograph command called `load_sketch` that does all of this in one shot:

```
Input:  Lean source code (string)
Output: JSON with either compilation errors or structured sorry information with hashes
```

## Exact Input/Output Specification

### Input

The input is a Lean 4 source code string. This code has its `import` statements **already stripped** — imports are pre-loaded into the Pantograph environment. The input only contains the body: `set_option` directives, definitions, theorems, lemmas, etc.

Example input:
```lean
set_option maxHeartbeats 0
set_option synthInstance.maxSize 128
set_option pp.fullNames true
-- ... more options ...

theorem foo (n : Nat) : n + 0 = n := by sorry

theorem bar (a b : Nat) : a + b = b + a := by
  sorry
```

### Output: Success Case (file compiles)

When the file compiles successfully (no errors), output JSON to stdout:

```json
{
  "units": [
    {
      "code": "theorem foo (n : Nat) : n + 0 = n := by sorry",
      "sorrys": [
        {
          "sorry_pos": 42,
          "state": "n : Nat\n⊢ n + 0 = n",
          "hash": "a1b2c3d4e5f6..."  
        }
      ]
    },
    {
      "code": "theorem bar (a b : Nat) : a + b = b + a := by\n  sorry",
      "sorrys": [
        {
          "sorry_pos": 52,
          "state": "a b : Nat\n⊢ a + b = b + a",
          "hash": "f7e8d9c0b1a2..."  
        }
      ]
    }
  ]
}
```

Field definitions:

| Field | Type | Description |
|---|---|---|
| `units` | array | One entry per compilation unit (each `theorem`/`lemma`/`def` is a unit) |
| `units[i].code` | string | The source code of this compilation unit (just this theorem/def, not the whole file) |
| `units[i].sorrys` | array | One entry per `sorry` in this unit |
| `units[i].sorrys[j].sorry_pos` | int | **UTF-8 codepoint offset** of the `sorry` keyword within this unit's `code` string. 0-indexed. See [Sorry Position Calculation](#sorry-position-calculation). |
| `units[i].sorrys[j].state` | string | The pretty-printed goal state at this `sorry`. This is the string representation of the goal as Lean would display it (hypotheses + ⊢ + target type). |
| `units[i].sorrys[j].hash` | string | A unique hash that identifies this goal. Computed as `SHA256(pretty_printed_state + "_" + deep_hash_decimal_string)`, output as a hex string. See [Deep Hash Tactic](#deep-hash-tactic). |

### Output: Failure Case (compilation errors)

When the file has compilation errors, output:

```json
{
  "errors": [
    {
      "data": "unknown identifier 'foo'",
      "severity": "error",
      "line": 5,
      "column": 10
    }
  ]
}
```

| Field | Type | Description |
|---|---|---|
| `data` | string | Error message text |
| `severity` | string | `"error"`, `"warning"`, or `"information"` |
| `line` | int or null | 0-indexed line number within the input |
| `column` | int or null | 0-indexed column number |

### Error Handling

If **any** compilation unit has errors, return only `errors` (no `units`). Only extract goals and compute hashes when the entire file compiles without errors.

## Sorry Position Calculation

The `sorry_pos` value must be the **UTF-8 codepoint offset** (i.e. character index, not byte offset) of the first character of the `sorry` keyword, measured from the start of **that unit's `code` string** (not the whole file).

Pantograph internally uses byte offsets in `goal_src_boundaries`. You need to convert these to codepoint offsets:

```
sorry_byte_rel = sorry_byte_abs - unit.i_begin
sorry_pos = len(unit_code_bytes[:sorry_byte_rel].decode("utf-8"))
```

where `unit.i_begin` is the byte offset where this compilation unit starts in the input.

> **Important:** Lean source code uses Unicode extensively (e.g., `ℕ`, `⊢`, `→`). A single Unicode character can be multiple bytes in UTF-8, so byte offsets ≠ codepoint offsets. The output must use **codepoint offsets**.

## Deep Hash Tactic

For each `sorry` goal, you need to compute a "deep hash" that captures the semantic identity of the goal state. This hash accounts for the definitions of user-defined types/constants in the current file, not just the surface-level expression structure.

Here is the **exact Lean 4 code** for the deep hash tactic. This code should be loaded into the Pantograph environment before processing goals:

```lean
import Lean

open Lean Meta Elab Tactic

/-- Recursively collects binder names to ensure names like (a : ℕ) vs (b : ℕ) result in different hashes -/
def hashBinderDetails (e : Expr) : UInt64 :=
  match e with
  | .forallE n d b bi => mixHash (hash n) (mixHash (hash bi) (mixHash (hashBinderDetails d) (hashBinderDetails b)))
  | .lam n d b bi     => mixHash (hash n) (mixHash (hash bi) (mixHash (hashBinderDetails d) (hashBinderDetails b)))
  | .letE n t v b _  => mixHash (hash n) (mixHash (hashBinderDetails t) (mixHash (hashBinderDetails v) (hashBinderDetails b)))
  | .app f a         => mixHash (hashBinderDetails f) (hashBinderDetails a)
  | .mdata _ e       => hashBinderDetails e
  | .proj n i e      => mixHash (hash n) (mixHash (hash i) (hashBinderDetails e))
  | .bvar _
  | .fvar _
  | .mvar _
  | .sort _
  | .const _ _
  | .lit _           => 0

partial def getDeepHash (e : Expr) : StateRefT NameSet MetaM UInt64 := do
  -- 1. Start with the hash of the expression structure itself
  let mut h := e.hash
  h := mixHash h (hashBinderDetails e)
  let env ← getEnv

  -- 2. Iterate over all constants used in this expression
  for constName in e.getUsedConstants do
    if (← get).contains constName then continue
    modify (·.insert constName)

    -- Only recurse into constants defined in the CURRENT module (this file).
    -- `getModuleIdxFor?` returns `none` for local definitions.
    -- If we don't do this, we will hash the entire Prelude/Std lib.
    if env.getModuleIdxFor? constName |>.isNone then
      if let some info := env.find? constName then
        -- Standard value hashing
        if let some value := info.value? then
          h := mixHash h (← getDeepHash value)

        else if let .inductInfo val := info then
          -- Loop through all types in the mutual block
          for typeName in val.all do
            h := mixHash h (hash typeName)
            if let some typeInfo := env.find? typeName then
              h := mixHash h (← getDeepHash typeInfo.type)

              -- Make sure to recognize structures with distinct field names as distinct
              if isStructure env typeName then
                let fieldNames := getStructureFields env typeName
                for fieldName in fieldNames do
                  h := mixHash h (hash fieldName)

              -- Hash all constructors as before
              if let .inductInfo typeVal := typeInfo then
                for ctor in typeVal.ctors do
                  h := mixHash h (hash ctor)
                  if let some ctorInfo := env.find? ctor then
                    h := mixHash h (← getDeepHash ctorInfo.type)
  return h
```

For each sorry goal, the hash should be computed as follows (pseudocode):
```
1. Get the main goal metavariable
2. Revert all hypotheses into the goal (goal.revertAll)
3. Infer the type of the resulting metavariable 
4. Instantiate metavariables in the type
5. Run getDeepHash on the resulting expression
6. Output the hash as a decimal string (the UInt64 value)
```

In Lean tactic form, this is:
```lean
let hash ← withoutModifyingState do
  let g ← getMainGoal
  let g ← g.revertAll
  let t ← inferType (.mvar g)
  let t ← Lean.instantiateMVars t
  let (hash, _) ← (getDeepHash t).run {}
  return hash
```

## How This Maps to Existing Pantograph API

Currently, our Python code does this sequence:

1. **`server.load_sorry(lean_code)`** → returns `list[CompilationUnit]`
   - Each `CompilationUnit` has:
     - `i_begin`, `i_end`: byte range of this unit in the input
     - `messages`: list of diagnostic messages (errors, warnings)
     - `goal_state`: the `GoalState` object (if the unit has sorrys)
     - `goal_src_boundaries`: list of `(byte_start, byte_end)` for each sorry
     - `goal_state.goals`: list of `Goal` objects (one per sorry)

2. **For each goal:** `server.goal_tactic(goal_state, "log_state_deep_hash", site=goal_idx)`
   - `log_state_deep_hash` is a custom tactic that runs the deep hash code above
   - It uses `logInfo` to emit `"State Hash: {hash}"` as an info message
   - We extract the hash from the resulting `GoalState.messages`

3. **We combine:** `str(goal) + "_" + hash_string` → SHA256 → `unique_state_hash`
   - `str(goal)` is the pretty-printed goal state
   - `hash_string` is the decimal string from step 2

**What `load_sketch` should do:** All 3 steps above, combined into a single operation. The `hash` field in the output should be the final SHA256 hex string.

## Why No Separate Compile-Only Mode

There is **no need** for a separate compile-only mode. `load_sketch` handles both cases in a single call:

- **File compiles:** returns `units` with sorrys, goal states, and hashes (as specified above)
- **File has errors:** returns `errors` with proper diagnostic messages

> **Note:** The current Pantograph `load_sorry` has a limitation where calling it on code with compilation errors produces an unhelpful `"Coupling is not allowed in drafting"` error instead of the actual error messages. `load_sketch` must fix this — when compilation fails, it should return the real error messages in the `errors` array, not a coupling error.

## Pantograph Environment Setup

Before processing the user's code, the environment must be set up with:

1. **Imports:** The file's imports are loaded via Pantograph's import mechanism (e.g. `["Mathlib.Tactic", "Lean"]`). Note: `"Lean"` must always be included because the deep hash tactic needs it.

2. **Definitions:** The deep hash tactic code (shown above) must be loaded into the environment via `load_definitions` before processing any goals.

3. **Core options** are passed to Pantograph as core_options during server creation:
   ```
   maxHeartbeats=0
   synthInstance.maxSize=128
   pp.fullNames=true
   pp.structureInstances=true
   relaxedAutoImplicit=false
   autoImplicit=false
   pp.coercions.types=true
   pp.funBinderTypes=true
   pp.letVarTypes=true
   pp.piBinderTypes=true
   ```

## Edge Cases

1. **No sorrys:** If a unit compiles successfully with no `sorry` keywords, it should appear in `units` with an empty `sorrys` array, or be omitted entirely. Either is fine — we filter on our side.

2. **Multiple sorrys in one theorem:** A single theorem can have multiple `sorry` instances. Each becomes a separate entry in `sorrys[]` with its own position and hash.

3. **Mismatch between sorry count and goals:** If the number of `sorry` keywords doesn't match the number of goals returned by `load_sorry`, this should be reported as an error. This can happen with malformed code.

4. **Hash computation failure:** If the deep hash tactic fails on a goal (e.g., timeout), the sorry entry should still be included but with `deep_hash` set to `null` and an error message added.

## Summary of Deliverable

A new Pantograph command called `load_sketch` that:
1. Takes Lean source code as input
2. Compiles the file — returning proper compilation errors if it fails
3. For each sorry goal, computes the deep hash using the tactic code provided above
4. Outputs structured JSON to stdout with compilation units, sorry positions, goal states, and deep hashes

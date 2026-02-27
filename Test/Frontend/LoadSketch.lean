import LSpec
import Pantograph
import Repl
import Test.Common

namespace Pantograph.Test.Frontend.LoadSketch

open Pantograph.Repl
open Pantograph.Test

deriving instance Lean.ToJson for Protocol.FrontendLoadSketch

abbrev TestM α := TestT MainM α
abbrev Test := TestM Unit

/-- Execute a REPL command and check JSON output matches expected -/
def step { α β } [Lean.ToJson α] [Lean.ToJson β] (cmd: String) (payload: α)
    (expected: β) (name? : Option String := .none) : TestM Unit := do
  let payload := Lean.toJson payload
  let name := name?.getD s!"{cmd} {payload.compress}"
  let result ← Repl.execute { cmd, payload }
  checkEq name result.compress (Lean.toJson expected).compress

/-- Test that a file with compilation errors returns messages with severity "error" -/
def test_error : Test := do
  let file := "theorem bad : Nat := \"not_a_nat\""
  let expected : Protocol.FrontendLoadSketchResult := {
    units := #[{ code := file }],
    messages := #[
      { severity := "error",
        data := "type mismatch\n  \"not_a_nat\"\nhas type\n  String : Type\nbut is expected to have type\n  Nat : Type",
        line := .some 1, column := .some 21 },
      { severity := "error",
        data := "type of theorem 'bad' is not a proposition\n  Nat",
        line := .some 1, column := .some 0 },
    ],
  }
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    expected

/-- Test that a file with sorry returns units with sorry info -/
def test_sorry : Test := do
  let file := "theorem foo (n : Nat) : n + 0 = n := by sorry"
  let expected : Protocol.FrontendLoadSketchResult := {
    units := #[{
      code := file,
      sorrys := #[{ sorryPos := 40, state := "n : Nat\n⊢ n + 0 = n", hash := .some "8706917968646577540" }],
    }],
    messages := #[
      { severity := "warning", data := "declaration uses 'sorry'", line := .some 1, column := .some 8 },
    ],
  }
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    expected
  checkTrue "sorry at pos 40" ((file.drop 40).startsWith "sorry")

/-- Test a file with no sorrys at all -/
def test_no_sorry : Test := do
  let file := "theorem foo : 1 + 2 = 3 := rfl"
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    ({ units := #[{ code := file }] } : Protocol.FrontendLoadSketchResult)

/-- Test a file with multiple sorrys and Unicode (∧ is 3 bytes, 1 codepoint) -/
def test_multiple_sorrys : Test := do
  let file := "theorem foo (p q : Prop) : p ∧ q := And.intro (by sorry) (by sorry)"
  let expected : Protocol.FrontendLoadSketchResult := {
    units := #[{
      code := file,
      sorrys := #[
        { sorryPos := 50, state := "p q : Prop\n⊢ p", hash := .some "14989664986857665176" },
        { sorryPos := 61, state := "p q : Prop\n⊢ q", hash := .some "9565438305214937880" },
      ],
    }],
    messages := #[
      { severity := "warning", data := "declaration uses 'sorry'", line := .some 1, column := .some 8 },
    ],
  }
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    expected
  checkTrue "sorry at pos 50" ((file.drop 50).startsWith "sorry")
  checkTrue "sorry at pos 61" ((file.drop 61).startsWith "sorry")

/-- Test that two sorrys with the same goal produce the same hash -/
def test_same_hash_sorrys : Test := do
  let file := "theorem foo (p : Prop) : p ∧ p := And.intro (by sorry) (by sorry)"
  let expected : Protocol.FrontendLoadSketchResult := {
    units := #[{
      code := file,
      sorrys := #[
        { sorryPos := 48, state := "p : Prop\n⊢ p", hash := .some "17050012275340327640" },
        { sorryPos := 59, state := "p : Prop\n⊢ p", hash := .some "17050012275340327640" },
      ],
    }],
    messages := #[
      { severity := "warning", data := "declaration uses 'sorry'", line := .some 1, column := .some 8 },
    ],
  }
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    expected
  -- Verify both hashes are the same (they have the same goal)
  checkTrue "sorry at pos 48" ((file.drop 48).startsWith "sorry")
  checkTrue "sorry at pos 59" ((file.drop 59).startsWith "sorry")

/-- Test that same sorry goals get the same hash no matter where they are in the file -/
def test_same_hash_different_context : Test := do
  let file := "theorem bar1 : 1 = 1 := rfl\ntheorem q1 (n : Nat) : n + 0 = n := by sorry\ntheorem bar2 : True := trivial\ntheorem q2 (n :   Nat) :   n + 0 = n := by sorry"
  -- q1 and q2 have the same goal; their hashes should match
  let expected : Protocol.FrontendLoadSketchResult := {
    units := #[
      { code := "theorem bar1 : 1 = 1 := rfl\n" },
      { code := "theorem q1 (n : Nat) : n + 0 = n := by sorry\n",
        sorrys := #[{ sorryPos := 39, state := "n : Nat\n⊢ n + 0 = n", hash := .some "8706917968646577540" }] },
      { code := "theorem bar2 : True := trivial\n" },
      { code := "theorem q2 (n :   Nat) :   n + 0 = n := by sorry",
        sorrys := #[{ sorryPos := 43, state := "n : Nat\n⊢ n + 0 = n", hash := .some "8706917968646577540" }] },
    ],
    messages := #[
      { severity := "warning", data := "declaration uses 'sorry'", line := .some 2, column := .some 8 },
      { severity := "warning", data := "declaration uses 'sorry'", line := .some 4, column := .some 8 },
    ],
  }
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    expected

/-- Test that same conclusion but with an extra `have` hypothesis produces a different hash -/
def test_different_hash_extra_have : Test := do
  -- q1: `n : Nat ⊢ n + 0 = n`
  -- q2: `n : Nat, h : 1 = 1 ⊢ n + 0 = n` (extra hypothesis from `have`)
  let file := "theorem q1 (n : Nat) : n + 0 = n := by sorry\ntheorem q2 (n : Nat) : n + 0 = n := by have h : 1 = 1 := rfl; sorry"
  let expected : Protocol.FrontendLoadSketchResult := {
    units := #[
      { code := "theorem q1 (n : Nat) : n + 0 = n := by sorry\n",
        sorrys := #[{ sorryPos := 39, state := "n : Nat\n⊢ n + 0 = n", hash := .some "8706917968646577540" }] },
      { code := "theorem q2 (n : Nat) : n + 0 = n := by have h : 1 = 1 := rfl; sorry",
        sorrys := #[{ sorryPos := 62, state := "n : Nat\nh : 1 = 1\n⊢ n + 0 = n", hash := .some "6845054299218473680" }] },
    ],
    messages := #[
      { severity := "warning", data := "declaration uses 'sorry'", line := .some 1, column := .some 8 },
      { severity := "warning", data := "declaration uses 'sorry'", line := .some 2, column := .some 8 },
    ],
  }
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    expected

/-- Test that when code has a compilation error (referencing a non-existent constant),
`frontend.process` misleadingly returns "Coupling is not allowed in drafting",
while `load_sketch` correctly returns the actual compilation error in messages. -/
def test_compilation_error_not_coupling : Test := do
  -- Nat.nonExistentFunc doesn't exist — this is a genuine compilation error
  let file := "theorem foo : Nat.nonExistentFunc 0 = 0 := by sorry"
  -- frontend.process with sorrys: true gives a misleading coupling error
  step "frontend.process"
    (Lean.Json.mkObj [("file", file), ("sorrys", true),
      ("readHeader", false), ("inheritEnv", false), ("newConstants", false),
      ("typeErrorsAsGoals", false)])
    (Lean.Json.mkObj [("error", "exception"), ("desc", "Coupling is not allowed in drafting")])
  -- load_sketch correctly returns the real compilation error in messages
  let expected : Protocol.FrontendLoadSketchResult := {
    units := #[{ code := file }],
    messages := #[
      { severity := "error", data := "unknown constant 'Nat.nonExistentFunc'", line := .some 1, column := .some 14 },
    ],
  }
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    expected

/-- Test with two units: one with compilation error and one with actual coupling.
`frontend.process` returns only a coupling error for the whole file, while
`load_sketch` reports both issues in messages. -/
def test_multi_unit_errors : Test := do
  -- Unit 1: real compilation error; Unit 2: actual coupling (sorry in type)
  let file := "theorem foo : Nat.nonExistentFunc 0 = 0 := by sorry\ntheorem bar : (by sorry : Nat) = 0 := by sorry"
  -- frontend.process with sorrys: true gives a single coupling error for the whole file
  step "frontend.process"
    (Lean.Json.mkObj [("file", file), ("sorrys", true),
      ("readHeader", false), ("inheritEnv", false), ("newConstants", false),
      ("typeErrorsAsGoals", false)])
    (Lean.Json.mkObj [("error", "exception"), ("desc", "Coupling is not allowed in drafting")])
  -- load_sketch reports both errors in messages, plus both units (with empty sorrys)
  let expected : Protocol.FrontendLoadSketchResult := {
    units := #[
      { code := "theorem foo : Nat.nonExistentFunc 0 = 0 := by sorry\n" },
      { code := "theorem bar : (by sorry : Nat) = 0 := by sorry" },
    ],
    messages := #[
      { severity := "error", data := "unknown constant 'Nat.nonExistentFunc'", line := .some 1, column := .some 14 },
      { severity := "warning", data := "declaration uses 'sorry'", line := .some 2, column := .some 8 },
      { severity := "error",
        data := "Coupling error in `theorem bar : (by sorry : Nat) = 0 := by sorry`: the type signature contains sorry, preventing goal extraction" },
    ],
  }
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    expected

/-- Test: apply? on an unprovable goal (False) leaves a sorry behind.
apply? generates many noisy suggestions (info messages) but can't actually prove False.
Critically, the sorry it leaves behind is NOT detected by collectSorrys (sorrys array is empty). -/
def test_apply_search : Test := do
  let file := "theorem foo : False := by apply?"
  let payload := Lean.toJson ({ file } : Protocol.FrontendLoadSketch)
  let result ← Repl.execute { cmd := "frontend.load_sketch", payload }
  match Lean.fromJson? result (α := Protocol.FrontendLoadSketchResult) with
  | .error e => checkTrue s!"Failed to parse result: {e}" false
  | .ok parsed =>
    -- Units should match exactly: one unit with code and empty sorrys
    checkEq "units" parsed.units #[{ code := file : Protocol.SketchUnit }]
    -- Should contain the exact "declaration uses 'sorry'" warning
    let sorryWarning : Protocol.DiagnosticMessage :=
      { severity := "warning", data := "declaration uses 'sorry'", line := .some 1, column := .some 8 }
    checkTrue "has 'declaration uses sorry' warning" (parsed.messages.contains sorryWarning)
    -- After removing the sorry warning, all remaining should be "information"
    let rest := parsed.messages.erase sorryWarning
    checkTrue "has info suggestions" (0 < rest.size)
    checkTrue "all remaining messages are information"
      (rest.all fun m => m.severity == "information")

def runTestSuite (env : Lean.Environment) (steps : Test): IO LSpec.TestSeq := do
  let coreContext ← createCoreContext #[]
  let mainM : MainM LSpec.TestSeq := runTest steps
  mainM.run { coreContext } |>.run' { env }

def suite (env : Lean.Environment) : List (String × IO LSpec.TestSeq) :=
  let tests := [
    ("load_sketch error", test_error),
    ("load_sketch sorry", test_sorry),
    ("load_sketch no sorry", test_no_sorry),
    ("load_sketch multiple sorrys", test_multiple_sorrys),
    ("load_sketch same hash sorrys", test_same_hash_sorrys),
    ("load_sketch same hash different context", test_same_hash_different_context),
    ("load_sketch different hash extra have", test_different_hash_extra_have),
    ("load_sketch compilation error not coupling", test_compilation_error_not_coupling),
    ("load_sketch multi unit errors", test_multi_unit_errors),
    ("load_sketch apply search", test_apply_search),
  ]
  tests.map (fun (name, test) => (name, runTestSuite env test))

end Pantograph.Test.Frontend.LoadSketch

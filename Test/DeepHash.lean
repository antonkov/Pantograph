import Pantograph.DeepHash

open Lean Meta Elab Term
open Pantograph

/-- hash_test checks that the hash of two expressions differ.

Usage:
  hash_test
    <commands defining things>
  compareTo
    <commands defining different things>
  checkName <name>
-/
elab "hash_test" fst:command* "compareTo" snd:command* "checkName" n:ident : command => do
  let hash1 ← withoutModifyingEnv do
    for c in fst do
      Command.elabCommand c
    Command.liftTermElabM do
      let name ← realizeGlobalConstNoOverload n
      let (h, _) ← (getDeepHash (Lean.mkConst name)).run {}
      return h
  let hash2 ← withoutModifyingEnv do
    for c in snd do
      Command.elabCommand c
    Command.liftTermElabM do
      let name ← realizeGlobalConstNoOverload n
      let (h, _) ← (getDeepHash (Lean.mkConst name)).run {}
      return h

  if hash1 == hash2 then
    throwError "Hashes are identical ({hash1}), but were expected to differ for {n}!"
  else
    logInfo m!"Success: Hashes differ for {n}.\nHash 1: {hash1}\nHash 2: {hash2}"

-- TEST 1: different values for a definition
hash_test
  def h1 := 3
compareTo
  def h1 := 4
checkName h1

-- TEST 2: different field names in a structure
hash_test
  structure MyPairA where
    fst : Nat
    snd : Nat
compareTo
  structure MyPairA where
    first : Nat  -- different field name
    second : Nat -- different field name
checkName MyPairA

-- TEST 3: different types in a structure field
hash_test
  structure MyBoxA where
    val : Nat
    flag : Bool
compareTo
  structure MyBoxA where
    val : Nat
    flag : Nat -- different type
checkName MyBoxA

-- TEST 4: change in mutual inductive definition
hash_test
  mutual
    inductive EvenyA : Nat → Prop
      | zero : EvenyA 0
      | succ : ∀ n, OddyA n → EvenyA (n + 1)
    inductive OddyA : Nat → Prop
      | succ : ∀ n, EvenyA n → OddyA (n + 1)
  end
compareTo
  mutual
    inductive EvenyA : Nat → Prop
      | zero : EvenyA 0
      | succ : ∀ n, OddyA n → EvenyA (n + 2) -- difference here
    inductive OddyA : Nat → Prop
      | succ : ∀ n, EvenyA n → OddyA (n + 1)
  end
checkName EvenyA

-- TEST 5: change in single inductive definition
hash_test
  inductive MyVecA (α : Type) : Nat → Type where
    | nil  : MyVecA α 0
    | cons : α → MyVecA α n → MyVecA α (n + 1)
compareTo
  inductive MyVecA (α : Type) : Nat → Type where
    | nil  : MyVecA α 1 -- difference here
    | cons : α → MyVecA α n → MyVecA α (n + 1)
checkName MyVecA

-- TEST 6: change in inductive constructor
hash_test
  inductive TreeA (α : Type) where
    | leaf : α → TreeA α
    | node : List (TreeA α) → TreeA α
compareTo
  inductive TreeA (α : Type) where
    | leaf : α → TreeA α
    | node : TreeA α → TreeA α -- difference here
checkName TreeA

-- TEST 7: identical definitions (should fail — hashes should be equal)
/--
error: Hashes are identical (17520633435037959864), but were expected to differ for h_eq!
-/
#guard_msgs (error) in
hash_test
  def h_eq := 10
compareTo
  def h_eq := 10
checkName h_eq

-- TEST 8: Theorem relying on a def, def changes
hash_test
  def dep_def := 10
  theorem dep_thm : dep_def = 10 := by exact sorryAx _ false
compareTo
  def dep_def := 20
  theorem dep_thm : dep_def = 10 := by exact sorryAx _ false
checkName dep_thm

-- TEST 9: Two identical theorems, relying on identical definitions
/--
error: Hashes are identical (13844563028480605988), but were expected to differ for dep_thm!
-/
#guard_msgs (error) in
hash_test
  def dep_def := 10
  theorem dep_thm : dep_def = 10 := by exact sorryAx _ false
compareTo
  def dep_def := 10
  theorem dep_thm : dep_def = 10 := by exact sorryAx _ false
checkName dep_thm

-- TEST 10: Two identical theorems
/--
error: Hashes are identical (2565909556594720160), but were expected to differ for thm!
-/
#guard_msgs (error) in
hash_test
  theorem thm : 10 = 10 := by exact sorryAx _ false
compareTo
  theorem thm : 10 = 10 := by exact sorryAx _ false
checkName thm

-- TEST 11: Removed, since we test only `theorems` and not lemmas.
-- we don't want to pull Mathlib dependency just for lemmas - very unlikely
-- lemmas will behave different.

-- TEST 12: Two theorems identical, except the hypothesis names differ
hash_test
  theorem t1 (a : Nat) (b : Nat) : a + b = b + a := by exact sorryAx _ false
compareTo
  theorem t1 (c : Nat) (d : Nat) : c + d = d + c := by exact sorryAx _ false
checkName t1

-- TEST 13: Two theorems identical, except for binder info (explicit vs implicit)
hash_test
  theorem t_bi (a : Nat) : a = a := by exact sorryAx _ false
compareTo
  theorem t_bi {a : Nat} : a = a := by exact sorryAx _ false
checkName t_bi

-- TEST 14: Two theorems identical, except for projection index (.1 vs .2)
hash_test
  theorem t_proj : (1, 2).1 = 1 := by exact sorryAx _ false
compareTo
  theorem t_proj : (1, 2).2 = 2 := by exact sorryAx _ false
checkName t_proj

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

/-- Test that a file with compilation errors returns the `errors` field -/
def test_error : Test := do
  let file := "theorem bad : Nat := \"not_a_nat\""
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    ({ errors := .some #[
      {
        data := "type mismatch\n  \"not_a_nat\"\nhas type\n  String : Type\nbut is expected to have type\n  Nat : Type",
        severity := "error",
        line := .some 1,
        column := .some 21,
      },
      {
        data := "type of theorem 'bad' is not a proposition\n  Nat",
        severity := "error",
        line := .some 1,
        column := .some 0,
      },
    ] } : Protocol.FrontendLoadSketchResult)

/-- Test that a file with sorry returns units with sorry info -/
def test_sorry : Test := do
  let file := "theorem foo (n : Nat) : n + 0 = n := by sorry"
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    ({ units := .some #[{
      code := file,
      sorrys := #[{
        sorryPos := 40,
        state := "n : Nat\n⊢ n + 0 = n",
      }],
    }] } : Protocol.FrontendLoadSketchResult)
  checkTrue "sorry at pos 40" ((file.drop 40).startsWith "sorry")

/-- Test a file with no sorrys at all -/
def test_no_sorry : Test := do
  let file := "theorem foo : 1 + 2 = 3 := rfl"
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    ({ units := .some #[{
      code := file,
    }] } : Protocol.FrontendLoadSketchResult)

/-- Test a file with multiple sorrys and Unicode (∧ is 3 bytes, 1 codepoint) -/
def test_multiple_sorrys : Test := do
  let file := "theorem foo (p q : Prop) : p ∧ q := And.intro (by sorry) (by sorry)"
  step "frontend.load_sketch"
    ({ file } : Protocol.FrontendLoadSketch)
    ({ units := .some #[{
      code := file,
      sorrys := #[
        { sorryPos := 50, state := "p q : Prop\n⊢ p" },
        { sorryPos := 61, state := "p q : Prop\n⊢ q" },
      ],
    }] } : Protocol.FrontendLoadSketchResult)
  checkTrue "sorry at pos 50" ((file.drop 50).startsWith "sorry")
  checkTrue "sorry at pos 61" ((file.drop 61).startsWith "sorry")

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
  ]
  tests.map (fun (name, test) => (name, runTestSuite env test))

end Pantograph.Test.Frontend.LoadSketch

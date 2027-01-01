import FastLDMI.Audit.ScalarMachine.Template
import FastLDMI.Audit.ScalarMachine.Correct
import FastLDMI.Numeric.Dynamic.Setup

/-!
# Static constants and setup arithmetic

Here D and C are fixed independently of the input size. Neither a power
nor an arbitrary natural literal is treated as a scalar operation.
-/

namespace FastLDMI.Audit.ScalarMachine

open Numeric Numeric.Machine Steps Steps.Evaluation

open Numeric.Dynamic.Margin

variable {A B C : Type} {f : A → B}

def products (p : Layout) : ℕ → Layout
  | 0 => .atom (.low 1)
  | d+1 => .seq (.pair (products p d) p) (.atom .times)

def successorText : ℕ → Layout
  | 0 => .atom (.low 0)
  | n+1 => .seq (.pair (successorText n) (.atom (.low 1))) (.atom .plus)

theorem power_layout (σ : ℕ → ℕ) {a : A → ℕ} (p : Prog a) (d : ℕ) :
    program σ (power p d) = products (program σ p) d := by
  induction d with
  | zero =>
    rw [power,program_cast]; rfl
  | succ d ih =>
    rw [power,program_cast,products,← ih]
    rfl

theorem literal_layout (σ : ℕ → ℕ) (A : Type) (n : ℕ) :
    program σ (literal A n) = successorText n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [literal,successorText,← ih]
    rfl

/-- The subprogram for the base is re-executed before each multiply. -/
def arithmeticLog (e : List Event) : ℕ → List Event
  | 0 => [.literal]
  | d+1 => arithmeticLog e d ++ e ++ [.store,.store] ++ [.jump] ++ [.arithmetic]

theorem power_events {a : A → ℕ} (p : Prog a) (x : A) (d : ℕ) :
    (runProg (power p d) x).events = arithmeticLog (runProg p x).events d := by
  induction d with
  | zero => rw [power,cast_run]; rfl
  | succ d ih =>
    rw [power,cast_run,arithmeticLog,← ih]
    rfl

theorem literal_events (x : A) (n : ℕ) :
    (runProg (literal A n) x).events = arithmeticLog [.literal] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [literal,arithmeticLog,← ih]
    rfl

theorem arithmeticLog_length (e : List Event) (d : ℕ) :
    (arithmeticLog e d).length = 1+d*(e.length+4) := by
  induction d with
  | zero => simp [arithmeticLog]
  | succ d ih =>
    simp only [arithmeticLog,List.length_append,List.length_cons,List.length_nil,
      ih,Nat.succ_mul]
    omega

theorem power_charge {a : A → ℕ} (p : Prog a) (x : A) (d : ℕ) :
    (power p d).time x = 1+d*(p.time x+4) := by
  rw [← (Steps.prog_exact _ _).2,power_events,arithmeticLog_length,(Steps.prog_exact p x).2]

theorem literal_charge (x : A) (n : ℕ) : (literal A n).time x = 1+5*n := by
  rw [← (Steps.prog_exact _ _).2,literal_events,arithmeticLog_length,Nat.mul_comm n]
  rfl

private theorem pair_text (σ : ℕ → ℕ) {g : A → C} (p : Prog f) (q : Prog g) :
    program σ (p.pair q) = .pair (program σ p) (program σ q) := rfl

private theorem seq_text (σ : ℕ → ℕ) {g : B → C} (p : Prog f) (q : Prog g) :
    program σ (p.seq q) = .seq (program σ p) (program σ q) := rfl

private theorem forward_text (σ : ℕ → ℕ) (n : ℕ) {g : (A × Fin n) × B → B}
    (p : Prog f) (q : Prog g) :
    program σ (Prog.forward n p q) =
      .forward (σ n) (program σ p) (program σ q) := rfl

private theorem branch_text (σ : ℕ → ℕ) {p : A → Prop} [DecidablePred p] {g : A → B}
    (test : Prog (fun x => decide (p x))) (a : Prog f) (b : Prog g) :
    program σ (Prog.branch test a b) =
      .branch (program σ test) (program σ a) (program σ b) := by
  unfold Prog.branch
  rw [program_cast]; rfl

/-- The full settings code is fixed apart from substituting the externally
computed dimension in loop extents. This also covers the two square roots. -/
theorem setup_layout (n D C : ℕ) :
    (program id (setup 0 D C)).plug (fun _ => n) = program id (setup n D C) := by
  rw [program_plug]
  simp only [setup, ceilingCode, roofCode, counterCode, Prog.snd, Prog.fst, Prog.times,
    Prog.plus, Prog.lt, Prog.le, power_layout, literal_layout,
    forward_text, branch_text, pair_text, seq_text]
  rfl

end FastLDMI.Audit.ScalarMachine

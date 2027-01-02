import NR15.Flag.DyadCount

/-! For a fixed span, test the whole span and its parent. The
horizon truncates the active mask. Unrelated entries outside the
horizon are never interpreted as surviving copies. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Dyad
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k l t m n w h : ℕ} {P : ℕ → Prop}
    {ι : Type*} {T : ι → ℝ}


abbrev Life := ℕ × Grid Bool
abbrev Span := ℕ × ℕ
abbrev Probe := Life × Span × ℕ

def alive (x : Life) (i : ℕ) (t : ℕ) := t < x.1 ∧ x.2 t i = true
def all (x : Life) (s : Span) (i : ℕ) :=
  scan true (fun t b => b && decide (s.1*s.2+t < x.1) && x.2 (s.1*s.2+t) i)
def checked (z : Probe) := all z.1 z.2.1 z.2.2 z.2.1.1
def larger (s : Span) : Span := (2*s.1,s.2/2)
def selected (z : Probe) := checked z && !(checked (z.1,larger z.2.1,z.2.2))

variable {x : Life} {s : Span}

theorem all_iff (n : ℕ) :
    all x s i n = true ↔ ∀ j < n, alive x i (s.1*s.2+j) := by
  induction n with
  | zero => simp [all,scan]
  | succ n ih =>
    change (all x s i n && decide (s.1*s.2+n < x.1) && x.2 (s.1*s.2+n) i) = true ↔ _
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih,and_assoc]
    exact (Nat.forall_lt_succ_right).symm

theorem checked_iff : checked (x,s,i) = true ↔ Whole (alive x i) s.1 s.2 := by
  rw [checked,all_iff]
  dsimp only
  constructor
  · intro u t p
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p.1
    apply u
    rw [Inside,Nat.mul_succ] at p
    omega
  intro u j p
  apply u
  rw [Inside,Nat.mul_succ]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left p _⟩

theorem selected_iff : selected (x,s,i) = true ↔ Chosen (alive x i) s.1 s.2 := by
  simp only [selected,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,checked_iff,larger]
  rfl

end NR15.Flag.Dyad

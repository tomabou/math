import NR15.Flag.PanelSort

/-! Assign every surviving period of a copy to maximal dyadic
intervals, using the same time convention for forward and reverse
applications. A time means a stage, not a boundary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Dyad
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k l t m n w h : ℕ} {P : ℕ → Prop}
    {ι : Type*} {T : ι → ℝ}


def Inside (w k t : ℕ) := w*k ≤ t ∧ t < w*(k+1)
def Whole (P : ℕ → Prop) (w k : ℕ) := ∀ t, Inside w k t → P t
def Chosen (P : ℕ → Prop) (w k : ℕ) :=
  Whole P w k ∧ ¬ Whole P (2*w) (k/2)

theorem inside_iff (d : 0 < w) : Inside w k i ↔ i/w = k := by
  rw [Inside,mul_comm w k,mul_comm w (k+1),← Nat.le_div_iff_mul_le d,← Nat.div_lt_iff_lt_mul d]
  omega

theorem here (d : 0 < w) : Inside w (i/w) i := (inside_iff d).mpr rfl

theorem unique (x : Inside w a i) (y : Inside w b i) : a = b := by
  have d : 0 < w := Nat.pos_of_ne_zero (by intro u; rw [Inside,u] at x; simp at x)
  exact ((inside_iff d).mp x).symm.trans ((inside_iff d).mp y)

theorem parent (x : Inside w a i) : Inside (2*w) (a/2) i := by
  have p : 2*(a/2) ≤ a := by omega
  have q : a+1 ≤ 2*(a/2+1) := by omega
  unfold Inside
  rw [mul_comm 2 w,mul_assoc,mul_assoc]
  exact ⟨(Nat.mul_le_mul_left w p).trans x.1,x.2.trans_le (Nat.mul_le_mul_left w q)⟩

theorem begins (d : 0 < w) : Inside w k (w*k) := by
  exact ⟨le_rfl,by rw [Nat.mul_succ]; omega⟩

theorem ends (d : 0 < w) : Inside w k (w*(k+1)-1) := by
  rw [Inside,Nat.mul_succ]
  omega

theorem fits (d : 0 < w) (bound : ∀ t, P t → t < n) (u : Whole P w k) :
    w*(k+1) ≤ n := by
  have x := bound _ (u _ (ends d)); omega

theorem current (d : 0 < w) (u : Inside w k i) (p : Whole P w k) :
    Whole P w (i/w) := by
  rw [(inside_iff d).mp u]; exact p

theorem down (u : Whole P (2*w) (t/(2*w))) (d : 0 < w) :
    Whole P w (t/w) := by
  have h := parent (here (i:=t) d)
  have e := (inside_iff (by omega : 0 < 2*w)).mp h
  rw [e] at u
  exact fun _ h => u _ (parent h)

def Full (P : ℕ → Prop) (t l : ℕ) := Whole P (2^l) (t/(2^l))
def Used (P : ℕ → Prop) (t l : ℕ) := Chosen P (2^l) (t/(2^l))

theorem whole_mono (e : a ≤ b) (u : Full P t b) : Full P t a := by
  induction b, e using Nat.le_induction with
  | base => exact u
  | succ b _ ih =>
    apply ih
    unfold Full at *
    rw [pow_succ'] at u
    exact down u (by positivity)

theorem at_level : Used P t l ↔ Full P t l ∧ ¬ Full P t (l+1) := by
  simp only [Used,Full,Chosen,pow_succ',Nat.div_div_eq_div_mul,show 2*2^l=2^l*2 from mul_comm _ _]

end NR15.Flag.Dyad

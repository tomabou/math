import FastLDMI.Motion.Orthogonal

/-!
# Restricting the augmented motion to the original coordinates
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Motion
open Polar Port Star Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m : V → V} {B : Matrix V V K} {t : Finset V} {i j a : V}
  {q : V → ℤ} {c : ℤ} {s : State (H V) K} {d : Decision V K}

namespace Decision
variable (d) (m : V → V)

def down (i : V) := (d.mode i = .pin ∧ m i = i) ∨ (d.mode i = .full ∧ d.group i ≠ i)

def step (i : V) : ℤ :=
  match d.mode i with
  | .off => 0
  | .pin => if m i = i then -1 else 1
  | .full => if d.group i = i then 1 else -1

def rate (i : V) := if d.group i = i then 0 else d.row i
def column (i : V) := col i (d.group i) (d.rate i)

omit [Fintype V] [Field K] in
theorem step_neg (i : V) : d.step m i = -1 ↔ d.down m i := by
  cases e : d.mode i <;> simp [step,e,down]

omit [Fintype V] [Field K] in
theorem step_zero (i : V) : d.step m i = 0 ↔ d.mode i = .off := by
  cases e : d.mode i <;> simp [step,e] <;> split <;> simp

omit [Fintype V] [Field K] in
theorem options (i : V) : d.step m i = -1 ∨ d.step m i = 0 ∨ d.step m i = 1 := by
  cases e : d.mode i <;> simp [step,e] <;> tauto

end Decision

def Clear (m : V → V) (d : Decision V K) (B : Matrix V V K) : Prop :=
  ∀ ⦃i j⦄, d.group i ≠ d.group j → (d.down m i ∨ d.mode i = .off) →
    d.down m j → d.column i ⬝ᵥ B *ᵥ d.column j = 0

namespace Base
variable (u : Base m B t) (w : Stopped m B t) (x : s.Closed u.proper.model)
include x w

theorem active_iff (i : V) : (plan m B t s).down m i ↔ s.free (problem m B t) (inl i) := by
  by_cases n : i ∈ t
  · have k : s.mode (inl i) = .full := by
      rw [State.mode,u.terminal_tag w x n]
      simpa [State.mode,u.artificial_tag w x] using u.artificial x i
    simp [plan,Motion.lower,n,Decision.down,State.free,k,u.terminal_tag w x n,
      show m i = i from u.alone.fix _ n]
  obtain ⟨j,_,y⟩ := u.real w x.valid n
  simp [plan,Motion.lower,n,Decision.down,State.free,problem,head,y,erase]

theorem project (k : (plan m B t s).down m i ∨ (plan m B t s).mode i = .off) :
    pos (s.finalCol (problem m B t) (inl i)) = (plan m B t s).column i := by
  have z : (plan m B t s).rate i = (plan m B t s).row i := by
    rw [Decision.rate]
    split
    · exact ((u.shape w x).blank (i := i) (by
        intro f
        rcases k with (⟨p,_⟩|⟨_,a⟩)|o
        · rw [f] at p; contradiction
        · exact a (by assumption)
        · rw [f] at o; contradiction)).symm
    rfl
  rw [Decision.column,z]
  by_cases n : i ∈ t
  · ext a
    simp [plan,Motion.lower,State.finalCol,Scan.col,u.terminal_row x n,pos,unitVec,Pi.single_apply]
  obtain ⟨j,_,y⟩ := u.real w x.valid n
  ext a
  simp [plan,Motion.lower,State.finalCol,Scan.col,y,erase,pos,unitVec,Pi.single_apply]

theorem clear : Clear m (plan m B t s) B := by
  intro i j g p y
  have b : s.free (problem m B t) (inl i) ∨ s.mode (inl i) = .off := by
    rcases p with f|f
    · exact Or.inl ((u.active_iff w x _).mp f)
    right
    by_cases n : i ∈ t <;> simp [plan,Motion.lower,n] at f
    exact f
  have a := x.orthogonal b ((u.active_iff w x _).mp y)
    (fun e => g ((u.group_iff w x).mpr e))
  generalize e : s.finalCol (problem m B t) (inl i) = r at a
  generalize l : s.finalCol (problem m B t) (inl j) = z at a
  change r ⬝ᵥ extend B *ᵥ z = 0 at a
  rw [extend_mv,dotProduct,Fintype.sum_sum_type] at a
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,sum_const_zero,add_zero] at a
  change pos r ⬝ᵥ B *ᵥ pos z = 0 at a
  rwa [← e,← l,u.project w x p,u.project w x (Or.inl y)] at a

end Base
end FastLDMI.Motion

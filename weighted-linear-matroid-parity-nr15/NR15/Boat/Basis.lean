import NR15.Cascade.Screen
import NR15.Root.HiCourier
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boat

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR53.Skew Wedge Wedge.Spin Phys Front Branched
open NR15.Root.High NR15.Log NR15.Flag.Aux
open NR53.Phys.Reader NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n d p r k m l w : ℕ} [NeZero n]
  {i j : Fin n} {G A C D : Matrix (Fin n) (Fin n) F} {c : Mem F} {op : Sparse.Diagonal F}
  {Z : ℕ → Fin n → F} {π : Table F} {X : Set (Fin n)}
  {S : Selection r} {t : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) n}
  {x : Tableau F} {f : Replace.Packet F} {z : Cabinet F}


theorem exclusive (u : Transmit.Block d G) (a : G i j ≠ 0) :
    (i.val < d ↔ j.val < d) := by
  have v := congrArg (fun b : Matrix (Fin n) (Fin n) F => b i j) u
  dsimp only [restrictor] at v
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at v
  by_cases h : i.val < d <;> by_cases g : j.val < d <;> simp [h,g,a,Ne.symm a] at v ⊢

theorem line (u : Transmit.Block d G) (h : Line op G i) (x : Fin n → F) (v : Mem F)
    (e : ∀ j : Fin n, (i.val < d → j.val < d) → v j.val = x j) :
    (op i.val).2.1 * v i.val + (op i.val).2.2 * v (op i.val).1 = (G *ᵥ x) i := by
  obtain ⟨j,b,h⟩ := h
  have t : G i = (op i.val).2.1 • axis F i + (op i.val).2.2 • axis F j := funext h
  rw [Matrix.mulVec,show G i = _ from t,add_dotProduct,smul_dotProduct,smul_dotProduct,
    axis_dot,axis_dot,b,e i id]
  simp only [smul_eq_mul]
  by_cases q : (op i.val).2.2 = 0
  · rw [q,zero_mul,zero_mul]
  suffices i.val < d → j.val < d by rw [e j this]
  by_cases a : i = j
  · subst i; exact id
  have g : G i j ≠ 0 := by rw [h j]; simp [axis,Ne.symm a,q]
  exact (exclusive u g).mp


end NR15.Boat

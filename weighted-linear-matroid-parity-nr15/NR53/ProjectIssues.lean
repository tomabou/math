import NR53.ProjectRevised
import NR53.ReserveWork

/-! Connect both lists, including auxiliaries with vanishing final entry, to the local row and column accounts. This lemma takes the restriction on earlier permanent activities explicitly. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
include w
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
open Stages Phys Phys.Bands Activity
variable {M : Finset (Fin n)}

open Skew.Hubs.Guide
variable {A : Posted F (Fin n)}
  {T : Table F w.peel.Tops (Fin n)}

def Protects (A : Posted F (Fin n)) :=
  ∀ i, A.used i → ∀ j, j ≠ i → A.v i j ≠ 0 → ¬w.fixedOld j

def trials (A : Posted F (Fin n)) := univ.filter fun i => A.used i ∧ ¬w.guide.active i

def insertions (A : Posted F (Fin n)) := univ.filter fun i => i ∈ v.guide.needed A

include v
theorem trial_mem (s : Ledger v.res T A) (p : Sparse A)
    (c : Colored w.dye T A) (b : w.Protects A) :
    w.trials A ⊆ w.recruits univ := by
  intro i h
  obtain ⟨e,u,d⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨e,d,A.v i,s.space _ u,by rw [p.lead u];exact one_ne_zero,
    c.posted _ u,b _ u⟩

theorem insertion_mem (s : Ledger v.res T A) (b : w.Protects A) :
    w.insertions v A ⊆ w.inserts v univ := by
  intro i h
  obtain ⟨e,u⟩ := mem_filter.mp h
  have t := v.guide.needed_full s u
  obtain ⟨a,j,y,d,f⟩ := u
  exact mem_filter.mpr ⟨e,b j y i (Ne.symm d) f,(v.guide.hot i).mpr t,a⟩

theorem pay_lists (s : Ledger v.res T A) (p : Sparse A)
    (c : Colored w.dye T A) (b : w.Protects A) :
    fanWork x.1.1.1.1.1.2 (w.trials A) + fanWork x.1.1.1.1.1.2 (w.insertions v A)
      ≤ 3*ratePairs n x :=
  w.reserve_work v (w.trial_mem v s p c b) (w.insertion_mem v s b)

end Look
end NR53.Front

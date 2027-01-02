import NR15.Trace.Restrict
import NR53.TrailCard
import NR53.LevelExtent

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Trace
open NR53 NR53.Phys NR53.Phys.Bands Finset Matrix Skew Skew.Hubs Front Wedge Classical
open Packing PlateUse Level
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n}
  {a b root mate : Fin n → Fin n}
  {A B : Matrix (Fin n) (Fin n) F} {y : Fin n → F}
  {u : Fin n → Fin n → F} {d : Plate F n} {P : FamilyOut F (Fin n)} {t : ℕ}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {X : Cabinet F} {σ : Fin n → ℕ}

/-! Small sites are precisely the final interval under the last wide
site. We count from the bottom of a pile, where the saved coefficients
are in application order. -/
structure Mates (root mate : Fin n → Fin n) : Prop where
  fixed : ∀ i, root (mate i) = root i
  paired : ∀ i, mate i ≠ i
  other : ∀ i k, root k = root i → k ≠ i → k = mate i

theorem Mates.invol (w : Mates root mate) : Function.Involutive mate :=
  fun i => (w.other (mate i) i (w.fixed i).symm (w.paired i).symm).symm

def Together (X : Cabinet F) (root : Fin n → Fin n) :=
  ∀ i k, root i = root k → depth X i.val = depth X k.val

def countAt (X : Cabinet F) (σ : Fin n → ℕ) (i : Fin n) :=
  depth X i.val - max (σ i) (extent X i.val)

def scalarAt (X : Cabinet F) (i l : ℕ) :=
  ((X.2 i).2.2 l).2.2.1

theorem at_base (q : Slice X σ h a) (z : ∀ i, (h i).2.1 = 0) (i : Fin n) :
    depth X i.val = σ i := by
  have e := (q.pile i).height
  rw [past_depth,z] at e
  have := q.depth i
  omega

variable (v : Level.Sound n X) (q : Slice X σ h a)
  (r : Frame γ root s p h a j d P t T D g)
include v q r

omit r in
theorem all_small (w : ¬ IndexStack.wide j (fiber a j)) (e : a i = j) :
    extent X i.val ≤ σ i := by
  by_contra! t
  have y := (q.big v i).mp (wide_before v t)
  rw [e] at y
  exact w y

omit r in
theorem no_step (w : IndexStack.wide j (fiber a j)) :
    countAt X (raised σ a j) = countAt X σ := by
  funext i
  by_cases t : a i = j
  · have l : σ i < extent X i.val := (extent_iff v).mpr
      ((q.big v i).mpr (by rw [t];exact w))
    simp only [countAt,raised,ite_eq_left t]
    omega
  simp [countAt,raised,t]

theorem one_step (w : ¬ IndexStack.wide j (fiber a j)) (e : a i = j) :
    countAt X σ i = countAt X (raised σ a j) i + 1 ∧
    countAt X (raised σ a j) i = depth X i.val - σ i - 1 ∧
    scalarAt X i.val (countAt X (raised σ a j) i) = scalar a j d i := by
  have l := all_small v q w e
  have y := q.room (opening r.fixed r.branch) e
  have f : countAt X (raised σ a j) i = depth X i.val - σ i - 1 := by
    simp only [countAt,raised,ite_eq_left e]
    omega
  refine ⟨by rw [f,countAt]; omega,f,?_⟩
  have b := r.branch.points.coeff i e
  rw [(q.pile i).last (r.branch.points.exists_at i e),Pile.top,past_data,past_depth] at b
  rw [f,PlateUse.scalar,replacePart,ite_eq_left e]
  exact b

end NR15.Trace

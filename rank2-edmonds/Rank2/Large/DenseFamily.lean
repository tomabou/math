import Rank2.Large.Order
import Rank2.Large.SetOps
import Rank2.Large.Dense
import Rank2.Large.Cells

/-! Several output projections in parallel. All expose the same
input labels and are updated on the same new labels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Dense
open Matrix Submodule Finset

variable {E I U K : Type} [Field K] [DecidableEq K]
    [Fintype E] [Online.Address E] [Fintype I] [Online.Address I] [Fintype U] [Online.Address U] [DecidableEq E] [DecidableEq I] [DecidableEq U]
    {g : Gauge K} {N b : ℕ} {A Y : U → Matrix E I K} {J : U → Finset E}
    {S D : Finset I} {P : U → Matrix E E K}

abbrev Family (U E I : Type) := Table U (Mat E I)

def lift (A : U → Matrix E I K) : Family U E I K := fun i => A i

def group (S D : Finset I) (J : U → Finset E) :
    Flow (Family U E I) (Family U E I) (U → Finset E) :=
  (PutMask.difference D S).bind fun l =>
    Flow.each (fun u => run univ l (J u)) J

def total (U E I : Type) [Fintype U] [Fintype E] [Fintype I] (d : ℕ) :=
  Fintype.card I*22 + Fintype.card U*(d*cost (Fintype.card E) (Fintype.card I)+4)

def State (A Y : U → Matrix E I K) (J : U → Finset E) (S : Finset I) :=
  ∃ P : U → Matrix E E K, (∀ i, Chart (P i) (J i) (space (A i) S)) ∧
    ∀ i, Y i = P i * A i

omit [DecidableEq I] [DecidableEq K] [DecidableEq U] [Fintype I] [Fintype U] [Online.Address E] [Online.Address I] [Online.Address U] in
theorem initial (A : U → Matrix E I K) : State A A (fun _ => ∅) ∅ :=
  ⟨fun _ => 1,fun _ => by simpa [space] using Chart.initial K E,fun _ => by simp⟩

omit [DecidableEq U] [DecidableEq I] [Fintype U] [DecidableEq K] [Online.Address E] [Online.Address I] [Online.Address U] in
theorem State.small (h : State A Y J S) (ha : ∀ i, Small g b (A i))
    (he : Fintype.card E ≤ N) (hi : Fintype.card I ≤ N) (i : U) :
    Small g (Residual.scalarH N b) (Y i) := by
  obtain ⟨P,hP,hy⟩ := h
  rw [hy]
  exact ((hP i).small (generated_space (ha i) S) he).mul (ha i) he he hi

omit [DecidableEq U] [Fintype U] [Fintype I] [DecidableEq K] [Online.Address E] [Online.Address I] [Online.Address U] in
theorem State.count (h : State A Y J S) (i : U) : (J i).card ≤ S.card := by
  obtain ⟨P,hP,hy⟩ := h
  rw [← (hP i).dim]
  exact (cols (A i)).size _

theorem group_ok (ha : ∀ i, Small g b (A i))
    (he : Fintype.card E ≤ N) (hi : Fintype.card I ≤ N)
    (hp : State A Y J S) (hs : S ⊆ D) :
    ∃ J' Y', (∀ i, J i ⊆ J' i) ∧ State A Y' J' D ∧
      Flow.Holds (group S D J) (height g) (lift Y) (lift Y') J'
        (total U E I (D.card-S.card)) (peak N b) := by
  obtain ⟨P,hP,hy⟩ := hp
  let R := fun (i : U) (y : Mat E I K) (J' : Finset E) =>
    J i ⊆ J' ∧ ∃ p, Chart p J' (space (A i) D) ∧ y = p*A i
  have hh (i : U) : ∃ y j, R i y j ∧
      Flow.Holds (run univ (Flow.orderedPart (D \ S)) (J i)) (height g) (lift Y i) y j
        ((D.card-S.card)*cost (Fintype.card E) (Fintype.card I)) (peak N b) := by
    obtain ⟨j,p,hj,hp,hr⟩ := all_ok (ha i) he hi (hP i) hs
    exact ⟨_,_,⟨hj,p,hp,rfl⟩,by unfold lift; rw [hy]; exact hr⟩
  obtain ⟨y,j,hj,hw⟩ := Flow.each_spec (x := lift Y) hh J
  choose P' hP' hy' using fun i => (hj i).2
  exact ⟨j,fun i => Matrix.of (y i),fun i => (hj i).1,⟨P',hP',hy'⟩,
    Flow.Holds.weaken (Flow.Holds.bind (PutMask.difference_ok D S (height g) (lift Y)) hw)
      le_rfl (by omega)⟩

end Rank2.Large.Dense

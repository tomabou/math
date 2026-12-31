import Rank2.Union.Choose

/-! Sizes for the bit audit of weighted component merging. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

namespace Flat
variable {H H' : Flat m K} {t : Ends m} {d : Change m} {a b i j : Line m}

theorem Picked.subset (h : H.Valid) (hp : H.Picked t c d) :
    (H.applyChange t c d).live ⊆ H.live :=
  h.live_mono (hp.valid h) (fun _ hv => ((hp.rep h).mp hv).1)

theorem Picked.fiber (_h : H.Valid) (_hp : H.Picked t c d)
    (ha : a ∈ (H.applyChange t c d).live) :
    H.toRoute.fiber (H.root a) ⊆
    (H.applyChange t c d).toRoute.fiber ((H.applyChange t c d).root a) := by
  intro i hi
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  simp only [applyChange,move,Route.move,he,and_true]
  split
  next hoff =>
    apply Finset.mem_filter.mpr
    have h' : a ∈ H.live.filter (fun x => H.root x ≠ d.i) := by
      simpa only [applyChange,move,Route.move,hoff,ite_true] using ha
    exact ⟨hi,by rw [he]; exact (Finset.mem_filter.mp h').2⟩
  next => exact hi

theorem Picked.size (h : H.Valid) (hp : H.Picked t c d)
    (ha : a ∈ (H.applyChange t c d).live)
    (hb : b ∈ (H.applyChange t c d).live)
    (he : (H.applyChange t c d).root a = (H.applyChange t c d).root b)
    (hn : H.root a ≠ H.root b) :
    (H.toRoute.fiber (H.root a)).card + (H.toRoute.fiber (H.root b)).card ≤
    ((H.applyChange t c d).toRoute.fiber ((H.applyChange t c d).root a)).card := by
  have hd : Disjoint (H.toRoute.fiber (H.root a)) (H.toRoute.fiber (H.root b)) := by
    exact Finset.disjoint_left.mpr fun _ hl hr =>
      hn ((Finset.mem_filter.mp hl).2.symm.trans (Finset.mem_filter.mp hr).2)
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  exact Finset.union_subset (hp.fiber h ha) (he.symm ▸ hp.fiber h hb)

theorem Picked.changed (h : H.Valid) (hp : H.Picked t c d)
    (ha : a ∈ (H.applyChange t c d).live) (he : H.root a = d.i) :
    d.off = false ∧ (H.applyChange t c d).root a = d.j := by
  have hn := ((hp.valid h).nz a).mpr ha
  simp only [applyChange,move,he,ite_true] at hn
  have hf : d.off = false := by
    cases ho : d.off
    · rfl
    · exact ((mul_ne_zero_iff.mp hn).2 (hp.step.flag.mp ho)).elim
  exact ⟨hf,by simp [applyChange,move,Route.move,he]⟩

theorem Picked.weight (h : H.Valid) (hp : H.Picked t c d)
    (ha : a ∈ (H.applyChange t c d).live) (he : H.root a = H.root b) :
    (H.applyChange t c d).wt a / (H.applyChange t c d).wt b = H.wt a / H.wt b := by
  by_cases hz : H.root a = d.i
  · have hn := ((hp.valid h).nz a).mpr ha
    simp only [applyChange,move,hz,ite_true] at hn
    simp only [applyChange,move,← he,hz,ite_true,mul_div_mul_right _ _ (mul_ne_zero_iff.mp hn).2]
  · simp only [applyChange,move,← he,hz,ite_false]

end Flat
end Rank2.Local

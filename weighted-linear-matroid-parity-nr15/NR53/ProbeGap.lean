import NR53.Quotes
import NR53.ReadRows

/-! Unit trials have finite answers whenever the original complete
basis exists. Their normalized readings give exactly the doubled
trial slack used by rule 3. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
open Wedge Skew.Hubs
variable {I H : Type} [Fintype I] [DecidableEq I]
  {D : Family F I (Name p S)} {R : Hubs D H} {place : End p S → I} {g : I → Prop}
  {m : ℕ} {L : Prices r m} {w : Fin p → ℤ} {M : ℕ} {i : ↥S}

namespace Physical
variable (q : Physical A e R place g) (u : Completed A J S)
include q u

theorem has_offer (full : Completed A K ∅) (w : Fin p → ℤ)
    (L : Prices r m) (M : ℕ) (i : ↥S) : ∃ v, offer R J w L M i v := by
  obtain ⟨J',T',y,a⟩ := each_unit_has_partner u full i.property
  refine ⟨2*slack w L J S J' T' + 2*(M:ℤ) + 2*L.price i.val,?_⟩
  rw [q.offer_iff u]
  exact ⟨_,_,y,a,by omega⟩

theorem gaps {f : ↥S → ℤ}
    (a : ∀ i : ↥S, BestPrice (offer R J w L M i) (f i)) :
    Locations.Gaps A w L J S (fun i => f i - 2*(M:ℤ) - 2*L.price i.val) := by
  intro i
  refine ⟨(q.offer_iff u _).mp (a i).1,?_⟩
  rintro y ⟨K,T,h,m,rfl⟩
  have z := (a i).2 (2*slack w L J S K T + 2*(M:ℤ) + 2*L.price i.val)
    ((q.offer_iff u _).mpr ⟨_,_,h,m,by omega⟩)
  dsimp only
  omega

theorem from_readout (full : Completed A K ∅) {f : ↥S → Bool × ℤ}
    (a : ∀ i : ↥S, Trials.Good (offer R J w L M i) (f i)) :
    Locations.Gaps A w L J S (fun i => (f i).2 - 2*(M:ℤ) - 2*L.price i.val) :=
  q.gaps u (f := fun i => (f i).2) fun i =>
    (a i).2 ((a i).1.mpr (q.has_offer u full w L M i))

end Physical
end NR53.Ordinary

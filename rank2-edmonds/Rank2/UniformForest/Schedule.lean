import Rank2.UniformForest.Expand
import Rank2.Forest.RebuildWake
import Mathlib.Data.Finset.Sort

/-! Increasing physical pivot columns determine the logical order. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest Online
namespace Activation
variable {I : Type} [Fintype I] {e : I → Fin p}

theorem monotone (he : Function.Injective e) :
    StrictMono (Rebuild.map e) := by
  let s := Finset.univ.image e
  have h : s.card = Fintype.card I :=
    (Finset.card_image_of_injective Finset.univ he).trans Finset.card_univ
  let t : I → s := fun i => ⟨e i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have ht : Function.Bijective t := by
    refine ⟨fun i j h => he (congrArg Subtype.val h),?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨i,rfl⟩
  let u := Equiv.ofBijective t ht
  let f := (s.orderIsoOfFin h).toEquiv.trans u.symm
  have hf : e ∘ f = (s.orderEmbOfFin h : _ → _) := by
    funext i
    exact congrArg Subtype.val (u.apply_symm_apply ((s.orderIsoOfFin h) i))
  have hw : ∃ g : Fin (Fintype.card I) ≃ I, StrictMono (e ∘ g) :=
    ⟨f, by rw [hf]; exact (s.orderEmbOfFin h).strictMono⟩
  unfold Rebuild.map Rebuild.schedule
  rw [dite_eq_left hw]
  exact hw.choose_spec

theorem order (he : Function.Injective e) (s : Finset (Fin p))
    (hs : s = Finset.univ.image e) :
    ∀ i : Fin (Fintype.card I), Rebuild.map e i = (Online.ordered s)[i.val]'(by
      rw [length_ordered,hs,Finset.card_image_of_injective _ he,Finset.card_univ]
      exact i.isLt) := by
  have hc : s.card = Fintype.card I := by
    rw [hs,Finset.card_image_of_injective _ he,Finset.card_univ]
  have hm := Finset.orderEmbOfFin_unique hc
    (f:=Rebuild.map e)
    (fun i => by rw [hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (monotone he)
  intro i
  rw [hm,Finset.orderEmbOfFin_apply]
  rfl

end Activation
end Rank2.UniformForest

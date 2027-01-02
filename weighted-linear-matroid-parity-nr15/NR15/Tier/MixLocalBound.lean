import NR15.Tier.MixPassage
/-! The first pass retains at most as many local slots as black
rows. This follows from independence, even when the reindexed
stem no longer occupies the physical pivot slot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)

variable {R D : ℕ} {dark : Bool} {G : Grid F}


theorem supported_count {I K : Type} [Fintype I] [Fintype K] {m : ℕ}
    {v : K → I → F} (w : LinearIndependent F v)
    (g : I → ℕ) (u : Function.Injective g)
    (e : ∀ k i, v k i ≠ 0 → g i < m) : Fintype.card K ≤ m := by
  let T := {i : I // g i < m}
  let v' : K → T → F := fun k i => v k i.val
  let l : (T → F) →ₗ[F] I → F := {
    toFun := fun a i => if h : g i < m then a ⟨i,h⟩ else 0
    map_add' := by intro a b; funext i; simp only [Pi.add_apply]; split <;> simp
    map_smul' := by intro t a; funext i; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp }
  have r : l ∘ v' = v := by
    funext k i
    simp only [Function.comp_apply,l,v',LinearMap.coe_mk,AddHom.coe_mk]
    split
    · rfl
    next h => exact (not_ne_iff.mp (mt (e k i) h)).symm
  have y : LinearIndependent F v' := LinearIndependent.of_comp l (r.symm ▸ w)
  let c : T → Fin m := fun i => ⟨_,i.property⟩
  have z : Function.Injective c :=
    fun i j e => Subtype.ext (u (congrArg Fin.val e))
  exact y.fintype_card_le_finrank.trans
    ((Module.finrank_pi F).le.trans ((Fintype.card_le_of_injective c z).trans_eq
      (Fintype.card_fin _)))

theorem kept {i : b.J} (h : b.a.Small i)
    (a : b.Y α β i) (w : b.shade α β (b.slot α β i a) = true)
    (l : Axis (b.a.d.box i)) (z : b.a.d.localVector α β i a l ≠ 0) :
    (number (b.a.d.box i) l).val < b.mass i := by
  have m : b.a.d.entire α β (b.a.d.slot α β i a) (b.a.d.lift i l) ≠ 0 := by
    rw [b.a.d.is_slot,b.a.d.lift_value]
    exact z
  have z' : (b.a.d.lift i l).val < Digit.height b.a.d.x :=
    (b.a.d.black_iff _).mp ((b.a.d.mono α β _ _ m).trans
      ((b.shade_slot α β h a).symm.trans w))
  apply ((b.a.d.localize i).site.axis_row (number (b.a.d.box i) l)).mpr
  change (physicalAxis (b.a.d.box i) (b.a.d.lift i) (number _ l)).val < _
  simp only [physicalAxis,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]
  exact z'

theorem count (i : b.J) (h : b.a.Small i) :
    (Passage.list (b.pass α β R D true G) (key i)).1 ≤ b.mass i := by
  let a := b.pass α β R D true G
  let n := (Passage.list a (key i)).1
  let p := Passage.indexed a (key i)
  let f : Fin n → b.Y α β i :=
    (finCongr (b.width_at α β (R:=R) (D:=D) (dark:=true) (G:=G) i)) ∘ Stream.mapSlot p
  have z : Function.Injective f := (finCongr _).injective.comp (Stream.map_inj p)
  have w : LinearIndependent F (b.a.d.localVector α β i ∘ f) :=
    (Market.independent (b.a.d.result α β i)).comp f z
  have c : Function.Injective (fun l => (number (b.a.d.box i) l).val) :=
    Fin.val_injective.comp (number (b.a.d.box i)).injective
  have e (k : Fin n) : b.shade α β (b.slot α β i (f k)) = true :=
    (b.flagged_slot α β (R:=R) (D:=D) (dark:=true) (G:=G) i (f k)).mp
      ((p.lower _ k.isLt).2.1) rfl
  exact (Fintype.card_fin n).symm.le.trans
    (supported_count w _ c (fun k => b.kept α β h (f k) (e k)))

end Hybrid
end NR15.Tier.Market

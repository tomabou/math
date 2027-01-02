import NR15.Flag.HarborRow

/-! Verify the full mixed rectangle by skew extension and the
monochromatic vanishing law. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR53 NR53.Phys NR53.Phys.Bands NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front NR53.Skew NR53.Skew.Hubs NR53.Packing Finset Matrix Module
open NR15.Root.Tags NR15.Tier.Tree NR15.Run NR15.Tier NR15.Root
open Numerical Course Sight Summit NR53.Branched
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N m : ℕ}
  {z₀ : NR53.Branched.Depot F} {M : Fold.Panel F} {y : Publication F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
  {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M (Branched.start z₀ 0) τ f)
  {ξ : Fold.Slot (Branched.start z₀ 0) → BasisAt F N} {γ : Fold.Slot (Branched.start z₀ 0) → TagAt N} {ψ : BasisAt F N}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  {δ : ℝ} (pos : 0 < δ) {z : Course.State F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)} {Q : H → Tagged F (Fin N) (Fin m)}
  {f₀ : Fin N → Prop} (stack : Stacked R (Branched.start z₀ 0) P)
  [Fintype U] [Fintype H] [DecidableEq H]
  [Fintype (Pillar R f₀)]
  (q : Calendar A τ f pay (Front.paint N (Branched.start z₀ 0).1.1) R (evalAt N (Branched.start z₀ 0).1.1.1.2) (piles N (Branched.start z₀ 0)) P (others R f₀) Q)
  (safe : Safe Q (others R f₀))
  (eq : ∀ i, y 0 i = Q (R.ofAxis i))
  (done : Course.Finished r.sound M y (Front.paint N (Branched.start z₀ 0).1.1) (Course.count N) z ξ γ ψ)
  {d : Pillar R f₀ → Ledger F N (Fin m)} {θ : ∀ l, (d l).Slot → Fin N}
  (g : ∀ l, Vault.Registered (Branched.start z₀ 0) y (Front.paint N (Branched.start z₀ 0).1.1) M z ψ (R.hub l.val) (d l) (θ l))
local notation "v₁" => load M z N (Level.count (Branched.start z₀ 0))
local notation "s₁" => Front.paint N (Prod.fst (Prod.fst (Branched.start z₀ 0)))
variable {B : Pillar R f₀ → Prop} {U₀ : Mem Bool}
local notation "X₁" => Branched.start z₀ 0
local notation "p₁" => (((v₁),U₀) : Dock F)
local notation "c₁" => Atlas.chosen ψ U₀
local notation "m₁" => (view (p₁))

variable (w : Mask B U₀)
local notation "q₁" => ((M,z) : Vault.Shelf F)
local notation "n₁" => Course.visits N (Level.count (X₁))
local notation "u₁" => showAt (p₁)
local notation "b₁" => (((p₁),book (v₁)) : File F)


include r stack q eq g w
theorem hue (i : Fin N) : solid (s₁) ((s₁) i) ((c₁) i) := by
  by_cases t : Mixed.Raw B i
  · rw [Atlas.chosen,(w i).mpr t]
    exact fun _ m => congrArg _ (Sight.same_axis m)
  unfold Mixed.Raw at t
  push Not at t
  obtain ⟨l,h,b,o⟩ := t
  obtain ⟨a,rfl⟩ := cover r stack q eq g l i b o
  rw [row stack g w l h a, Summit.paint_ok _ _ (align θ l a)]
  exact (g l).color a ▸ (valid r stack eq g l).hues a

theorem pale (i j : Fin N) (si : Level.count (X₁) ≤ i.val)
    (sj : Level.count (X₁) ≤ j.val) :
    (matrixForm D.form).val ((c₁) i) ((c₁) j) = 0 := by
  by_contra a
  obtain ⟨b,h,m⟩ := TF.supports a
  rw [← LinearMap.flip_apply] at m
  obtain ⟨a,t,v⟩ := TF.supports m
  rw [LinearMap.flip_apply] at v
  have u := (Crown.legal stack a b v).2
  rw [hue r stack q eq g w i a t,hue r stack q eq g w j b h,
    (paint_ok _ _).white i si,(paint_ok _ _).white j sj] at u
  norm_num at u

include done
theorem value (i j : Fin N) :
    Fold.edgeAt (Level.count (X₁)) (Mixed.row (u₁)) i.val j.val =
      (matrixForm D.form).val ((c₁) i) ((c₁) j) := by
  have t (a b : Fin N) (h : a.val < Level.count (X₁)) :
      Mixed.row (u₁) a.val b.val = (matrixForm D.form).val ((c₁) a) ((c₁) b) :=
    (rectangle_in (fun i j => Atlas.pairs (m₁) j i) h b.isLt).trans
      (Atlas.pairs_at (U₀:=U₀) r done stack b h)
  rw [Fold.edgeAt]
  split
  next h => exact t i j h
  next h =>
    split
    next e =>
      rw [t j i e,zero_sub]
      exact (D.form.skew _ _).symm
    next e =>
      exact (pale r stack q eq g w i j (not_lt.mp h) (not_lt.mp e)).symm

theorem stored : Mixed.Stored d B z₀ (align θ) (c₁) (u₁) :=
  ⟨fun i _ _ _ e => Option.some.inj ((g i).inj e),
    fun l _ => own stack g l,fun l _ => cover r stack q eq g l,
    fun l _ => color g l,row stack g w,fun l h a => (active stack g w l h a).1,
    fun l h a => (active stack g w l h a).2.1,
    fun l h a => (active stack g w l h a).2.2,inactive r w,
    fun i j _ => value r stack q eq done g w i j⟩

end NR15.Flag.Ordered.Bottom.Pass.Harbor

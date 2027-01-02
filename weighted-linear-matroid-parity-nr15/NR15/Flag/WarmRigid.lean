import NR15.Flag.AuxComplete
import NR15.Flag.FloodHeavy
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)



/-- The unmasked coefficient and the height agree strictly below a
retained test.  This is stronger than agreement only at level prices. -/
structure Rigid (z : Layer R p s h P) (k : H)
    (z' : Layer R' p' s' h' P') (k' : H') (σ : Fin N → Fin M)
    (I : ChildrenAt z k ≃ ChildrenAt z' k') : Prop extends Relation z k z' k' σ I where
  coeff : ∀ i ∈ grove R k, z'.coeff (σ i) = z.coeff i
  length : (h' (R'.hub k')).1 = (h (R.hub k)).1

namespace Rigid
variable (v : Rigid z k z' k' σ I)
include v

theorem upper : p' (R'.hub k') + (h' (R'.hub k')).1 =
    p (R.hub k) + (h (R.hub k)).1 := by
  have e := v.rate (R.hub k) (R.own k)
  rw [← v.pair.pin] at e
  simp only [Drain.before,Wedge.home,Hubs.own,adjust,ite_true,v.length] at e
  rw [v.length];omega

theorem linear {w : Fin N → F} (a : w ∈ zone F (grove R k)) :
    z'.L (send F σ w) = send F σ (z.L w) := by
  apply localized (A:=z'.L.comp (send F σ)) (B:=(send F σ).comp z.L) a
  intro i e
  have i₀ : R.ofAxis i = k := e
  have i₁ : R'.ofAxis (σ i) = k' := v.maps _ e
  rw [LinearMap.comp_apply,LinearMap.comp_apply,send_axis,Peel.L,Peel.L,offset_axis,
    offset_axis,map_add,map_smul,send_axis,send_axis,v.coeff _ e]
  simp only [Wedge.home,i₀,i₁,v.pair.pin]

theorem raw {w : Fin N → F} (a : w ∈ zone F (grove R k)) :
    Shadow.raw z' k' (send F σ w) = Shadow.raw z k w := by
  rw [Shadow.raw,LinearMap.comp_apply,v.linear a,v.pair.pin]
  exact send_at v.inj (Shadow.raw_zone z a) (R.own k)

theorem adjust_at {w : Fin N → F} (a : w ∈ zone F (grove R k)) (b : ℤ) :
    Shadow.adjustAt z' k' b (send F σ w) = Shadow.adjustAt z k b w := by
  rw [Shadow.adjustAt,Shadow.adjustAt,v.upper,v.raw a]

theorem amend_at {w y : Fin N → F} (a : w ∈ zone F (grove R k))
    (u : y ∈ zone F (grove R k)) (b : ℤ) :
    Shadow.amend z' k' (send F σ y) b (send F σ w) =
      send F σ (Shadow.amend z k y b w) := by
  rw [Shadow.amend,Shadow.amend,v.linear a,v.linear u,v.adjust_at a,map_sub,map_smul]

variable {W : Fin N → Fin N → F} {W' : Fin M → Fin M → F}
    (c : ∀ i ∈ grove R k, W' (σ i) = send F σ (W i))
    (ws : ∀ j : ChildrenAt z k, Physical x s (g+1) (childAt z k j) W)
include c ws r

theorem pumped (i) (l : i ∈ grove R k) :
    Flood.pump z' k' W' (σ i) = send F σ (Flood.pump z k W i) := by
  have a := (Flood.sample r ws l).here
  have j := (Flood.pivot r ws).here
  have e : σ i = R'.hub k' ↔ i = R.hub k := by
    rw [v.pair.pin]
    exact ⟨fun h => v.inj l (R.own k) h,congrArg _⟩
  simp only [Flood.pump,Flood.fare,e]
  rw [v.rate _ l,c _ l,
    v.adjust_at a,v.linear a,v.pair.pin,c _ (R.own k),v.linear j,map_sub,map_smul]

end Rigid
end NR15.Flag.Aux

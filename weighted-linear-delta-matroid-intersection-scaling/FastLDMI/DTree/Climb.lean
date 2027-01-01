import FastLDMI.DTree.Faced

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}


/-! # Climbing through a lower fuse, the pending transition and positive length -/

variable {α : Fin k} {D : Finset W} {Q : Rep W K}

def pulledRow (s : Traverse.Entry V K) (ρ : W → V) (o : W) :=
  exactRow (s.item.low.q ∘ ρ) o (s.item.row ∘ ρ)

def crossed (s : Traverse.Entry V K) (ρ : W → V) :=
  tight (s.item.low.q ∘ ρ) (s.item.low.B.submatrix ρ ρ)

def wire (s : Traverse.Entry V K) (ρ : W → V) (o h : W) :=
  (arrow s ρ o h).read (s.item.low.q ∘ ρ)

namespace Warp
variable (w : Warp (J α) ρ o h) (z : Route.Locus policy J)
include w z

omit [DecidableEq W] in
theorem grouped : ∀ i j, (z.stage α).m (ρ i) = (z.stage α).m (ρ j) →
    down (J α) ρ i = down (J α) ρ j :=
  fun i j d => name_eq.mpr ((((z.step α).inside (w.span.mem i)).1.symm.trans d).trans
    ((z.step α).inside (w.span.mem j)).1)

theorem folded (σ : V ≃ Fin m) (D : Finset W) :
    pulled z σ α.isLt ρ * graph D (0 : Matrix W W K) =
      (arrow (J α) ρ o h).change * (fuse o ((J α).item.row ∘ ρ)
      ((J α).item.low.B.submatrix ρ ρ) * (pulled z σ α.isLt.le ρ * graph D (0 : Matrix W W K))) := by
  rw [pulled_warp w σ,pulled_weave _ _ _ (w.grouped z),Matrix.mul_assoc,Matrix.mul_assoc]

theorem climb {r v : W → K} (k : Faced z σ α.isLt.le ρ D Q)
    (m : Meets (fuse o (pulledRow (J α) ρ o) (crossed (J α) ρ) * Q)
      o (r ᵥ* wire (J α) ρ o h) v) :
    Raised z σ α.isLt ρ h ⟨D,wire (J α) ρ o h *ᵥ v⟩ ∧
      r ⬝ᵥ wire (J α) ρ o h *ᵥ v ≠ 0 := by
  have u := z.step α
  have t := w.valid u
  have q := w.ready u
  have s := w.alt u
  have c := w.allowed u
  have p := (fuse_price q s c).toIso.map k.1
  have g := t.preserves.toIso.map p
  have k₀ := k.2
  rw [w.prices u] at k₀
  have y := (k₀.map (fuse_price q s c)).map t.preserves
  rw [fuse_lead q s c,t.exactMap] at y
  have b : Meets ((arrow (J α) ρ o h).exactMap ((J α).item.low.q ∘ ρ) *
      (fuse o (pulledRow (J α) ρ o) (crossed (J α) ρ) * Q))
      h r (wire (J α) ρ o h *ᵥ v) := by
    unfold Packet.exactMap
    rw [arrow_hub,arrow_origin]
    exact m.move t.basis.leading.unit
  obtain ⟨R,e,j⟩ := b.rise g (b.even g y) y u.positive
  refine ⟨⟨R,?_,j⟩,b.hit⟩
  change Faced z σ α.isLt ρ D R
  rw [Faced,w.folded z σ,w.grow u σ,amount_up w z σ]
  exact ⟨g,e⟩

end Warp

end
end FastLDMI.DTree

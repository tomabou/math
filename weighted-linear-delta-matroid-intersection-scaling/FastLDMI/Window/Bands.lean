import FastLDMI.Window.TwoSided

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

/-! # Pin hubs are precisely the lowering coordinates in expired groups -/

def Covers (x : Store V K) (z : Trace (H V)) :=
  ∀ h y f, x.m h = h → below x h = some (y,f) → z.on (inl h)

structure Lowering (x : Store V K) (d : Decision V K) (z : Trace (H V)) : Prop where
  left : ∀ i, z.on (inl i) ↔ d.down x.m i
  right : ∀ i, ¬z.on (inr i)

theorem Lowering.covers (r : Lowering x d z) (w : Tier.Move P Y x L d u θ) :
    Covers (stage P.mate x d u) z := by
  intro h y f m b
  obtain ⟨a,p,_⟩ := expires w m b
  exact (r.left _).mpr (Or.inl ⟨a,p⟩)

namespace Arrival
variable (w : Arrival x t)
include w

theorem crossing {j : H V} (k : drift x j ≠ 0) :
    ∃ h y f, x.m h = h ∧ below x h = some (y,f) ∧ (display x t).hub j = inl h ∧
      j ≠ inl h := by
  cases j with
  | inr i => exact (k rfl).elim
  | inl i =>
    change shear x i ≠ 0 at k
    cases p : below x i with
    | none => exact (k (shear_none p)).elim
    | some v =>
      obtain ⟨y,f⟩ := v
      have b := (below_eq (w.base.fix i)).trans p
      exact ⟨_,_,_,w.base.fix i,b,(w.hub_left (w.base.fix i) b).mpr ⟨i,rfl,rfl⟩,
        fun q => k (shear_fixed (inl.inj q).symm)⟩

theorem secondary {i : H V} (v : z.Ordered (display x t)) (s : Covers x z)
    (m : x.m h = h) (b : below x h = some (y,f)) (n : (display x t).hub i = inl h)
    (a : z.on i) : i = inl h := by
  rcases v.cell _ a with r|r
  · exact r.symm.trans n
  exact (v.passive _ a ((n.symm.trans r) ▸ s _ _ _ m b)).elim

end Arrival

end
end FastLDMI.Gliding

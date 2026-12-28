import GMP.Mutual.Version

/-!
# The mixed correction on the current completed tree
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

open Face.Stair

variable {J K : h.Peak} {p : h.Loose} {g : h.Group}
  {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug}
  {A L X Y : SignalSpace n m} {d : ℕ}

namespace Bag

variable {h} (B : h.Bag)

open GMP.Refresh Matrix

variable {o p₀ : Option h.Peak}

theorem paired_probes (run : Change.Lineage G.matrix s t h.code)
    (l : B.Unused c₁) (r : B.Unused c₂) (tie : h.age c₁ + h.age c₂ = 2*k+1)
    (v : B.Version c₁ o X) (w : B.Version c₂ p₀ Y) (apart : Separated o p₀) :
    B.table c₁ c₂ = h.plate c₁ c₂ +
      Refresh.probe h.K0 B.U (h.stencil c₁) X ⬝ᵥ B.K⁻¹ *ᵥ Refresh.probe h.K0 B.U (h.stencil c₂) Y := by
  have old : B.table c₁ c₂ = h.plate c₁ c₂ + B.vector c₁ ⬝ᵥ B.K⁻¹ *ᵥ B.vector c₂ := by
    rw [B.probe run l r tie]
    simp only [mulVec,dotProduct,mul_sum,mul_assoc]
  have rev := w.linear run (c₂ := c₁) (by rwa [add_comm]) l
  rw [B.reciprocal_K] at rev
  rw [old,B.new_probe,B.new_probe,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    v.linear run tie r,rev,v.both run w apart tie,add_zero,zero_add,add_zero]

noncomputable def entryWith (c₁ c₂ : h.Terminal) (X Y : SignalSpace n m) :=
  Refresh.mix B.U (h.stencil c₁) X ⬝ᵥ B.current *ᵥ Refresh.mix B.U (h.stencil c₂) Y +
    (X ⬝ᵥ h.stencil c₂ + h.stencil c₁ ⬝ᵥ Y + h.plate c₁ c₂ +
      h.stencil c₁ ⬝ᵥ h.K0 *ᵥ h.stencil c₂)

theorem combined_value (run : Change.Lineage G.matrix s t h.code)
    (l : B.Unused c₁) (r : B.Unused c₂) (tie : h.age c₁ + h.age c₂ = 2*k+1)
    (v : B.Version c₁ o X) (w : B.Version c₂ p₀ Y) (apart : Separated o p₀) :
    B.table c₁ c₂ = B.entryWith c₁ c₂ X Y := by
  have symm : h.K0.transpose = h.K0 := Matrix.ext (fun i j => h.K0_symm j i)
  rw [B.paired_probes run l r tie v w apart,show B.K = block h.K0 B.U from rfl,
    B.pivot.residual symm B.regular_K,B.pairing_restrict (fun _ nz => v.primary nz),
    dotProduct_comm _ (Refresh.restrict B.U Y),B.pairing_restrict (fun _ nz => w.primary nz),
    dotProduct_comm Y]
  simp only [entryWith,add_assoc]

end Bag
end GMP.Panels.FrozenChart

import GMP.Mutual.Exit

/-!
# From original positions of the correction to the full column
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

theorem cluster_area (v : h.InsideSignal J.val B.proposal C) :
    h.Within J.val B.proposal (h.majorPart C) :=
  fun _ nz => h.major_inside (h.peak J).1.1 v nz

theorem offset_at (J : h.Peak) (x : Node n m) (j : ℕ) (live : 0 < j) (b : Bool) (u : Node n m) :
    B.offset (h.exitAt J j x b) u =
      if u ∈ h.cluster J.val B.proposal then
        ∑ v, h.stencil (h.exitAt J j x b) v * h.K0 v u
      else 0 := by
  have step : j-1+1 = j := Nat.sub_add_cancel live
  simp only [exitAt,outlet,offset,step]
  rfl

theorem offset_area (J : h.Peak) (x : Node n m) (live : 0 < j) (b : Bool) :
    h.Within J.val B.proposal (B.offset (h.exitAt J j x b)) := by
  intro u nz
  rw [B.offset_at _ _ _ live] at nz
  exact not_not.mp (fun no => nz (ite_eq_right no))

theorem offset_dot (x : Node n m) (live : 0 < j) (b : Bool)
    (v : h.InsideSignal J.val B.proposal C) :
    B.offset (h.exitAt J j x b) ⬝ᵥ h.majorPart C =
      h.stencil (h.exitAt J j x b) ⬝ᵥ h.K0 *ᵥ h.majorPart C := by
  rw [Matrix.dotProduct_mulVec]
  apply sum_congr rfl
  intro u _
  by_cases off : h.majorPart C u = 0
  · rw [off,mul_zero,mul_zero]
  rw [B.offset_at _ _ _ live,ite_eq_left (B.cluster_area v _ off)]
  rfl

theorem make_version (high : h.base J.val < h.age c₁)
    (old : h.Within J.val B.proposal (B.offset c₁)) (new : h.Within J.val B.proposal X)
    (equal : ∀ C, h.Legal J.val B.proposal (h.age c₁) C →
      X ⬝ᵥ h.majorPart C = B.offset c₁ ⬝ᵥ h.majorPart C) :
    B.Version c₁ (some J) X := by
  refine .localize ⟨high,?_,?_⟩
  · intro x nz
    by_cases off : X x = 0
    · exact old x (fun e => nz (by rw [Pi.add_apply,e,off,add_zero]))
    exact new _ off
  exact fun C v => by rw [add_dotProduct,equal C v,CharTwo.add_self_eq_zero]

end Bag
end GMP.Panels.FrozenChart

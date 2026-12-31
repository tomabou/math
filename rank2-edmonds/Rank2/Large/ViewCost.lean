import Rank2.Large.Control

/-! The moving window pays deferred charges by new line and by
materialised dictionary. There are two global dictionaries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Fintype J] [Fintype C] [Fintype U] [Online.Address U]
  [Field K] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

open Residual Cache
variable {v v' v'' : View m I J C U}

namespace Program
variable (P)

def oneMove :=
  directCost P.kernels.N s + directCost P.kernels.N s +
    Fintype.card (C × Bool)*Dense.cost (Fintype.card U) (Fintype.card (Line m)) +
    Dense.cost (Fintype.card U) (Fintype.card (Line m))

def checkCost :=
  22*P.kernels.N + 22*P.kernels.N +
  Zones.guideW (Fin m) (Line m) C U 0 + Chunks.update U (Line m) 0

def checkPeak (b : ℕ) :=
  max (Residual.peak P.kernels.N P.kernels.c b)
    (max (Zones.guideH P.kernels.N (P.bucket b)) (Dense.peak P.kernels.N b))

def controlCost (v v' : View m I J C U) :=
  (v'.site.W.card-v.site.W.card)*P.oneMove +
    bill s P.kernels.N P.kernels.t v.Y.card v'.Y.card +
    bill s P.kernels.N P.kernels.t v.Z.card v'.Z.card

def controlCap :=
  P.maximum * P.oneMove +
    (P.kernels.N/s)*flushCost P.kernels.N P.kernels.t +
    (P.kernels.N/s)*flushCost P.kernels.N P.kernels.t

omit [Online.Address U] in
theorem control_join (h : v.Next v') (h' : v'.Next v'') :
    P.controlCost v v' + P.controlCost v' v'' = P.controlCost v v'' := by
  have e₁ := bill_join (card_le_card h.left) (card_le_card h'.left) s P.kernels.N P.kernels.t
  have e₂ := bill_join (card_le_card h.right) (card_le_card h'.right) s P.kernels.N P.kernels.t
  have e₃ : (v'.site.W.card-v.site.W.card)*P.oneMove +
      (v''.site.W.card-v'.site.W.card)*P.oneMove =
      (v''.site.W.card-v.site.W.card)*P.oneMove := by
    have hw := card_le_card h.coords
    have hw' := card_le_card h'.coords
    rw [← Nat.add_mul]
    congr 1
    omega
  unfold controlCost
  omega

omit [Online.Address U] in
theorem control_self (v : View m I J C U) : P.controlCost v v = 0 := by
  simp [controlCost,bill]

omit [Online.Address U] in
theorem control_fit (h : P.Fits) (hw : v'.site.W.card ≤ P.maximum) :
    P.controlCost v v' ≤ P.controlCap := by
  unfold controlCost controlCap bill
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans hw))
    (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (Nat.div_le_div_right
      ((card_le_univ _).trans h.rows)))))
    (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (Nat.div_le_div_right
      ((card_le_univ _).trans h.cols))))

theorem control_step (v v' : View m I J C U) :
    let d := v'.site.W.card-v.site.W.card
    (22*P.kernels.N + d*directCost P.kernels.N s +
        bill s P.kernels.N P.kernels.t v.Y.card v'.Y.card +
      (22*P.kernels.N + d*directCost P.kernels.N s +
        bill s P.kernels.N P.kernels.t v.Z.card v'.Z.card)) +
    (Zones.guideW (Fin m) (Line m) C U d + Chunks.update U (Line m) d) =
    P.checkCost + P.controlCost v v' := by
  dsimp only [checkCost,controlCost,oneMove,Zones.guideW,Dense.total,Chunks.update]
  ring

end Program
end Rank2.Large.Trial

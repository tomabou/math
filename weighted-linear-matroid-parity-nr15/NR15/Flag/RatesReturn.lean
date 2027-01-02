import NR15.Flag.RatesRoot
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
open NR53.Wedge.Spin.Deferred.Nested
variable {δ : ℝ} {n d p N H M a b t T k Q j J m r q C R B : ℕ}

namespace Shape
variable (s : Shape N H M)
include s

theorem book (dt : 0 < δ) (j : ℕ) :
    ((N+1:ℕ):ℝ)*(H*H:ℕ)*((j:ℝ)+1) ≤ 2*ground δ N H (M+j) B d := by
  have a : ((N+1:ℕ):ℝ) ≤ 2*(N:ℝ) := by push_cast;linarith only [s.plan.N_one]
  have b : (j:ℝ)+1 ≤ (M+j:ℕ) := by
    exact_mod_cast (by have := s.radius;omega : j+1 ≤ M+j)
  calc
    _ ≤ 2*(N:ℝ)*((H*H:ℕ):ℝ)*(M+j:ℕ) := by gcongr
    _ = 2*((N:ℝ)*H^2*(M+j:ℕ)) := by push_cast;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((main.trans (expand dt)).trans ground_zero) (by norm_num)

theorem envelope_log (dt : 0 < δ) (j : ℕ) (w : n ≤ N) :
    ((n+1:ℕ):ℝ)*(H*H:ℕ)*((j:ℝ)+1) ≤ envelope δ N H (M+j) B d :=
  (show ((n+1:ℕ):ℝ)*(H*H:ℕ)*((j:ℝ)+1) ≤ ((N+1:ℕ):ℝ)*(H*H:ℕ)*((j:ℝ)+1) from
    by gcongr).trans (affine_ground dt (s.book dt j) (by norm_num))

theorem envelope_return (dt : 0 < δ) (j : ℕ) :
    Returning.Bill δ N H M j ≤ envelope δ N H (M+j) B d := by
  have y : full δ N H M 0 0 ≤ ground δ N H (M+j) B d := by
    refine le_trans ?_ ground_zero
    unfold full gain L size
    gcongr
    omega
  have k : (N:ℝ)*H^2*M ≤ ground δ N H (M+j) B d :=
    (main.trans (expand dt)).trans y
  have w := (s.road dt).trans (mul_le_mul_of_nonneg_left y (by norm_num))
  apply affine_ground dt (c:=401000) _ (by norm_num)
  unfold Returning.Bill Shell.rollTime Shell.extra
  have a := s.book (B:=B) (d:=d) dt j
  push_cast at a ⊢
  linarith only [a,k,w,full_nn.trans y]

end Shape

end NR15.Flag.StaticCost


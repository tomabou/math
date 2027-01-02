import NR15.Root.HiInstance
import NR15.Root.HiRate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}


namespace Cell
variable (g : Program H δ c)
include g

theorem installed (v : Body F) (a : v.Valid c) : (install H v).Stable c :=
  ⟨a,g.init _ _ _ a.point⟩

theorem held (v : Body F) (a : v.Valid c) (j : H.k ≤ l) :
    (install H v).credit δ k ≤ v.credit δ k + Epoch.reserve δ l (size v.t) := by
  have i := (g.bounded _ _ _ (installed g v a).2).2
  exact add_le_add_right (i.trans
    (mul_le_mul_of_nonneg_right (Glide.bigger v.t _ _ j) (Nat.cast_nonneg _))) _

theorem pay_install (V : I → Body F) (a : ∀ i, (V i).Valid c) (j : H.k ≤ l) :
    Paid F (fun i => (V i).code) (fun i => (install H (V i)).code)
      (fun i => Epoch.reserve δ l (size (V i).t)) := by
  have b := Paid.input (F:=F) (a:=fun i => (V i).code)
    (T:=fun i => Epoch.reserve δ l (size (V i).t))
  have y := g.pay_start (fun i => size (V i).t) (fun i => (V i).d) (fun i => (V i).K)
    (fun i => (a i).point)
  refine b.pair ((b.snd.fst.congr (f:=fun i => Epoch.data (size (V i).t) (V i).d (V i).K)
    (fun i => by rw [Body.code_eq])).seq (y.mono (fun i => ?_)))
  exact mul_le_mul_of_nonneg_right (Glide.bigger _ _ _ j) (Nat.cast_nonneg _)

end Cell
end NR15.Root.High

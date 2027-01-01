import WLMI.Trials.BorderTrial
import WLMI.Pairs.Radix

/-! # Reusing the same padding for the two optimization goals -/
noncomputable section
namespace WLMI.Border
open WLMI.Flag Model Model.Build LV Dummy
variable {K : Type} [Field K] [DecidableEq K] {r n l t b d c Z : ℕ}
  {z : Alphabet K l} {P : Policy}
  (E : Gauss.Rect K r r d) (R : MM.Product K r (Dummy.size r n) r c)
  (hr : 0 < r) (A : Build K (fun _ : Full K r n => z) Z) (p : Call K (dim r n) l)

def init (u : Bool) :
    Build K (fun v : In K r n => (Dummy.prepare u v).2) (prepFee r n+2) :=
  (prepareCode u).proj₂

end WLMI.Border
end

/-! # Relating the padded output dimensions to the original number of columns -/
noncomputable section
namespace WLMI.Border
open WLMI.Flag Tiers LV Dummy
variable {K : Type} [Field K] [DecidableEq K] {r n t a : ℕ}

def height (n : ℕ) := logR n + 10

theorem dim_le (hn : r ≤ n) : dim r n ≤ 579*n := by
  unfold dim; have := size_le hn; omega

theorem height_le (hn : r ≤ n) : dim r n+dim r n+dim r n ≤ 2^height n := by
  have h : 2*n ≤ 2^logR n := Nat.le_pow_clog (by decide) _
  have := dim_le hn
  rw [height,pow_add]; norm_num; omega

end WLMI.Border
end

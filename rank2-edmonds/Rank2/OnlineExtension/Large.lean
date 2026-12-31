import Rank2.OnlineExtension.Detector
import Rank2.OnlineExtension.Ready

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

open UniformDense (Post)
variable [Field K] [DecidableEq K] {g : Gauge K}
    {f : Solver d m} {F : Family c} {peak : ℕ → ℕ} {B : Basic m K}

def direct (f : Solver d m) (h : K → ℕ) (B : Buf m K) : Run (ℕ × Support m) :=
  chain (scan h d d) fun z => f h z.saved B

def directWork (d w : ℕ) := d+24+d*48+w+16
def directPeak (peak : ℕ → ℕ) (d b : ℕ) := alphaH d + peak (b+alphaH d)

theorem Solves.direct_same (hf : Solves f full w peak) (h r : K → ℕ) (B : Buf m K) :
    Same (direct f h B) (direct f r B) :=
  (scan_same h r d).chain fun z => hf.same h r z.saved B

theorem Solves.grid (hf : Solves f full w peak) (hb : B.Small g b)
    (hp : (scan (height g) d d).val.small = 0) :
    Post (f (height g) (scan (height g) d d).val.saved B.buf)
      w (peak (b+alphaH d)) (Keeps full B) := by
  have h : b ≤ b+alphaH d := Nat.le_add_right ..
  exact hf.ok (b:=b+alphaH d) (B:=B)
    ⟨hb.1.mono h,hb.2.1.mono h,hb.2.2.mono h⟩
    ⟨scan_large _ hp,fun i => (scan_values g i).trans (by omega)⟩

theorem Solves.direct_ok (hf : Solves f full w peak) (hb : B.Small g b)
    (hd : ringChar K = 0 ∨ d ≤ ringChar K) :
    Post (direct f (height g) B.buf) (directWork d w) (directPeak peak d b) (Keeps full B) := by
  have h := hf.grid hb (no_overflow _ hd)
  refine ⟨h.val,?_,?_⟩
  · simp only [direct,chain,directWork,scan_work]
    exact Nat.add_le_add_right (Nat.add_le_add_left h.work _) _
  exact max_le ((scan_peak g _ _ le_rfl).trans (Nat.le_add_right ..))
    (h.peak.trans (Nat.le_add_left ..))

theorem direct_height (P : ℕ[X]) (c : ℕ) :
    ∃ Q : ℕ[X], ∀ m b : ℕ, directPeak (fun t => P.eval (m+t)) (capacity c m) b ≤ Q.eval (m+b) := by
  let L := fun u : ℕ × ℕ => u.1+u.2
  have hm : Poly L Prod.fst := Poly.basic fun _ => Nat.le_add_right ..
  have hb : Poly L Prod.snd := Poly.basic fun _ => Nat.le_add_left ..
  have hw := (Poly.const _ 1).add hm
  have hd : Poly L (fun x => capacity c x.1) := by
    simp only [capacity,pow_two]
    exact (Poly.const _ c).mul (hw.mul hw)
  have hz : Poly L (fun x => logarithm (capacity c x.1)) :=
    (hd.add (Poly.const _ 1)).mono fun _ => Nat.add_le_add_right (Nat.log_le_self ..) _
  have ha := ((Poly.const _ 2).mul hz).add (Poly.const _ 2)
  obtain ⟨Q,hQ⟩ := ha.add (Poly.eval P (hm.add (hb.add ha)))
  exact ⟨Q,fun m b => hQ (m,b)⟩

theorem direct_work (c : ℕ) (he : 2 ≤ δ) (hw : (w:ℝ) ≤ X*(width m:ℝ)^δ) :
    (directWork (capacity c m) w:ℝ) ≤ (49*c+X+40)*(width m:ℝ)^δ := by
  have h₁ := mul_le_mul_of_nonneg_left (width_sq he m) (show 0 ≤ 49*(c:ℝ) by positivity)
  have h₂ : (1:ℝ) ≤ (width m:ℝ)^δ := Real.one_le_rpow (width_one _) (by linarith)
  unfold directWork capacity
  push_cast
  linarith

theorem Rated.large (h : Rated F ε X P) (he : 0 < ε) :
    ∃ Q : ℕ[X], ∀ full m, ∃ w : ℕ, (w:ℝ) ≤ (49*c+X+40)*(width m:ℝ)^(exponent full ε) ∧
      ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {b : ℕ} {B : Basic m K},
        B.Small g b → (ringChar K = 0 ∨ capacity c m ≤ ringChar K) →
        Post (direct (F full m) (height g) B.buf) w (Q.eval (m+b)) (Keeps full B) := by
  obtain ⟨Q,hQ⟩ := direct_height P c
  refine ⟨Q,fun full m => ?_⟩
  obtain ⟨w,hf,hw⟩ := h full m
  exact ⟨_,direct_work c (by unfold exponent;split<;>linarith) hw,
    fun hb hd => (hf.direct_ok hb hd).mono le_rfl (hQ _ _)⟩

end Rank2.OnlineExtension

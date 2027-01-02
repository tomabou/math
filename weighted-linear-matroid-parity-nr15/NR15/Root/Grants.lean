import NR15.Root.Requests

/-! Construct the four rectangular families at the integer widths.
The long dimension is always the first one of the Ticket, even when
the query itself is wide. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Root.Short
open NR53 Real
variable {R G W n m w b : ℕ} {q p ε : ℝ}

structure Ready (R G W : ℕ) (q p : ℝ) : Prop where
  pos : 1 < R
  limit : 0 < G
  chart : Chart (level R G) q p
  mid : (W:ℝ) ≤ (R:ℝ)^q

namespace Ready
theorem light (hr : 1 < R) (hg : 0 < G) (hw : 0 < W) (s : useLight R G W) :
    Ready R G W (width R W) (price (level R G) (width R W)) := by
  simp only [useLight,Bool.and_eq_true,decide_eq_true_eq] at s
  exact ⟨hr,hg,on_light hr hg hw s.1.le s.2,width_fit hr hw⟩

theorem medium (hr : 1 < R) (hg : 0 < G) (s : useMedium R G) (hw : W^2 ≤ R) :
    Ready R G W (1/2) (2+level R G/2) := by
  simp only [useMedium,Bool.and_eq_true,decide_eq_true_eq] at s
  refine ⟨hr,hg,on_medium hr hg s.2.le,?_⟩
  rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by positivity) (by positivity)]
  exact_mod_cast hw

theorem no_width (hr : 1 < R) (hg : 0 < G) (s : G^5 ≤ R) :
    Ready R G 0 (1/2) (2+level R G/2) :=
  ⟨hr,hg,on_medium hr hg s,by simp; positivity⟩

variable (u : Ready R G W q p)
include u

theorem factor (n : ℕ) : Ticket .factor R G W n W R q p :=
  ⟨u.pos,u.limit,u.chart,by have := u.pos; omega,by simp [Kind.left],u.mid,u.mid⟩

theorem diagonal (n : ℕ) (small : m ≤ Short.diagonal R G) :
    Ticket .diagonal R G W n m (Short.diagonal R G) q p := by
  have d := (dimensions u.pos u.limit u.chart).1
  exact ⟨u.pos,u.limit,u.chart,d.pos,d.fits,(Nat.cast_le.mpr small).trans d.fits,u.mid⟩

theorem ordinary (n : ℕ) (small : m ≤ Short.ordinary R G) :
    Ticket .ordinary R G W n m R q p := by
  have d := (dimensions u.pos u.limit u.chart).2.1
  exact ⟨u.pos,u.limit,u.chart,by have := u.pos; omega,by simp [Kind.left],
    (Nat.cast_le.mpr small).trans d.fits,u.mid⟩

theorem ordinaryWide (n : ℕ) (small : m ≤ R) :
    Ticket .ordinaryWide R G W n m (Short.ordinary R G) q p := by
  have d := (dimensions u.pos u.limit u.chart).2.1
  exact ⟨u.pos,u.limit,u.chart,d.pos,d.fits,by simpa [Kind.right] using small,u.mid⟩

theorem pointer (n : ℕ) (small : m ≤ pointers R G) :
    Ticket .pointer R G W n m (rows R G) q p := by
  obtain ⟨a,b⟩ := (dimensions u.pos u.limit u.chart).2.2
  exact ⟨u.pos,u.limit,u.chart,b.pos,b.fits,(Nat.cast_le.mpr small).trans a.fits,u.mid⟩

theorem pointerWide (n : ℕ) (small : m ≤ rows R G) :
    Ticket .pointerWide R G W n m (pointers R G) q p := by
  obtain ⟨a,b⟩ := (dimensions u.pos u.limit u.chart).2.2
  exact ⟨u.pos,u.limit,u.chart,a.pos,a.fits,(Nat.cast_le.mpr small).trans b.fits,u.mid⟩

end Ready

def calls (R G : ℕ) : Kind → ℕ
  | .factor => G
  | .diagonal => G*splitCount G
  | .ordinary | .ordinaryWide => G*splitCount G^2
  | .pointer | .pointerWide => G^2*splitCount G

theorem call_bound (hr : 1 < R) (hg : 0 < G) (k : Kind) :
    (calls R G k:ℝ) ≤ 16*(R:ℝ)^(k.frequency (level R G)) := by
  have pr : (0:ℝ) < R := by positivity
  have a := pow_level hr hg
  have b := (splits hr hg).2
  have d : ((G*splitCount G:ℕ):ℝ) ≤ 16*(R:ℝ)^(level R G + ell (level R G)) := by
    rw [rpow_add pr,a,Nat.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (b.trans (by gcongr; norm_num)) (by positivity)
  have m : ((G*splitCount G^2:ℕ):ℝ) ≤ 16*(R:ℝ)^(1-mu (level R G)) := by
    rw [show 1-mu (level R G) = level R G + 2*ell (level R G) by unfold mu; ring,
      rpow_add pr,a,mul_comm (2:ℝ),rpow_mul pr.le,Real.rpow_two]
    push_cast
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 2)
      (Nat.cast_nonneg (α:=ℝ) G)).trans_eq (by ring)
  have t : ((G^2*splitCount G:ℕ):ℝ) ≤ 16*(R:ℝ)^(2*level R G+ell (level R G)) := by
    rw [rpow_add pr,mul_comm (2:ℝ),rpow_mul pr.le,Real.rpow_two,a,mul_left_comm]
    push_cast
    exact mul_le_mul_of_nonneg_left (b.trans (by gcongr; norm_num)) (by positivity)
  cases k
  · simp only [calls,Kind.frequency,a]; linarith
  · exact d
  · exact m
  · exact t
  · exact m
  · exact t

end NR15.Root.Short

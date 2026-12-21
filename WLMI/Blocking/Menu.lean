import WLMI.Blocking.EpochPhase

/-! # A finite list of admissible search parameters, indexed by deficit -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Menu
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l b j M χ t r f f' g u a s H₀ : ℕ}
  {D : Tab K n (n+n)} {p q : Wt (n+n)}
  {α : Weave.Good K l} {w : Bits (n+n) l} {F : Frame K n (n+n)}
  {A : Base K n d} {J : Bands.Rack K n h}

structure Choice (n k f M j b : ℕ) : Prop where
  pos : 0 < M
  split : M*2^j = 2*k
  height : M ≤ k
  upper : f ≤ k*M
  lower : k*M ≤ k+2*f
  fit : n*2^j ≤ b*k^2
  full : b*M^2*2^j ≤ 8*n

theorem Choice.power (hn : k^2 ≤ n) (hk : 0 < k) {M j : ℕ}
    (hp : 0 < M) (he : M*2^j = 2*k) (ha : M ≤ k)
    (hu : f ≤ k*M) (hl : k*M ≤ k+2*f) :
    Choice n k f M j (n*2^j/k^2+1) := by
  let x := n*2^j
  let b := x/k^2+1
  have hx : n ≤ x := Nat.le_mul_of_pos_right _ (by positivity)
  have hb : b*k^2 ≤ 2*x := by
    have h := Nat.div_mul_le_self x (k^2)
    unfold b; rw [add_mul,one_mul]; omega
  refine ⟨hp,he,ha,hu,hl,?_,?_⟩
  · exact (Nat.lt_mul_div_succ x (show 0 < k^2 by positivity)).le.trans_eq (mul_comm _ _)
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < k^2 by positivity)
    calc
      _ = b*k^2*M^2*2^j := by ring
      _ ≤ 2*x*M^2*2^j := by gcongr
      _ = 2*n*(M*2^j)^2 := by unfold x; ring
      _ = 8*n*k^2 := by rw [he]; ring

def units (k f : ℕ) := Nat.clog 2 f - Nat.clog 2 k
def width (k f : ℕ) := 2 ^ units k f
def height (k f : ℕ) := Nat.clog 2 k + 1 - units k f
def batch (n k f : ℕ) := n*2^height k f/k^2+1

theorem levels (hk : k = 2^g) (hn : k^2 ≤ n) (hf : f ≤ k^2) :
    Choice n k f (width k f) (height k f) (batch n k f) := by
  have hg : Nat.clog 2 k = g := by rw [hk, Nat.clog_pow _ _ (by decide)]
  have hp : 0 < k := hk.symm ▸ (by positivity : 0 < 2^g)
  have hm : units k f ≤ g := by
    have h : Nat.clog 2 f ≤ g*2 := Nat.clog_le_of_le_pow (by rw [pow_mul,←hk]; exact hf)
    unfold units; omega
  have he : width k f * 2^height k f = 2*k := by
    unfold width height
    rw [hg,←pow_add,Nat.add_sub_of_le (by omega),pow_succ',←hk]
  refine Choice.power hn hp (by unfold width; positivity) he ?_ ?_ ?_
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans_eq hk.symm
  · exact (Nat.le_pow_clog (by decide : 1 < 2) f).trans (by
      unfold width
      rw [show k*2^units k f = 2^(g+units k f) by rw [pow_add,←hk]]
      exact Nat.pow_le_pow_right (by decide) (by unfold units; omega))
  · by_cases h : Nat.clog 2 f ≤ g
    · simp [width,units,hg,Nat.sub_eq_zero_of_le h]
    rw [show k*width k f = 2^Nat.clog 2 f by
      unfold width units; rw [hg, show k * 2 ^ (Nat.clog 2 f - g) =
        2^(g+(Nat.clog 2 f-g)) by rw [pow_add,←hk],Nat.add_sub_of_le (by omega)]]
    have a : 1 < f := by
      have : 2^0 < f := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
      simpa using this
    have b := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) a
    conv_lhs => arg 2; rw [←Nat.succ_pred (by omega : Nat.clog 2 f ≠ 0)]
    rw [pow_succ]
    omega

variable (c : Choice n k f M j b)
include c

theorem Choice.width : 2^j ≤ 2*k := c.split ▸ Nat.le_mul_of_pos_left _ c.pos
theorem Choice.arm : b*2^j ≤ 8*n := by
  have h : b ≤ b*M^2 := Nat.le_mul_of_pos_right _ (pow_pos c.pos _)
  exact (Nat.mul_le_mul_right _ h).trans c.full
theorem Choice.nonzero (hn : 0 < n) : 0 < b := by
  have hu : 0 < b*k^2 := lt_of_lt_of_le (by positivity) c.fit
  exact Nat.pos_of_mul_pos_right hu
theorem Choice.depth (hh : n+n ≤ 2^h) (hk : k ≤ n) : j ≤ h := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact c.width.trans (by omega)

theorem Choice.thin {x : ℕ} (hk : 0 < k) (hw : (2*k)^200 ≤ n^93) (hx : x ≤ 2^j) :
    x^200 ≤ (b*x)^93 := by
  have hk₁ : k^186 ≤ (2*k)^186 := by gcongr; omega
  have hp : x^14*k^186 ≤ n^93 := by
    calc
      _ ≤ (2*k)^14*(2*k)^186 := Nat.mul_le_mul (Nat.pow_le_pow_left (hx.trans c.width) _) hk₁
      _ = (2*k)^200 := by rw [← pow_add]
      _ ≤ _ := hw
  have hn : n*x ≤ b*k^2 := (Nat.mul_le_mul_left _ hx).trans c.fit
  have hh : x^107 ≤ b^93 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hk 186)
    calc
      _ = x^14*k^186*x^93 := by rw [show x^107=x^14*x^93 from pow_add _ 14 93]; exact mul_right_comm ..
      _ ≤ n^93*x^93 := Nat.mul_le_mul_right _ hp
      _ = (n*x)^93 := (mul_pow ..).symm
      _ ≤ (b*k^2)^93 := Nat.pow_le_pow_left hn _
      _ = b^93*k^186 := by rw [mul_pow,← pow_mul]
  rw [mul_pow,show x^200=x^107*x^93 from pow_add _ 107 93]
  exact Nat.mul_le_mul_right _ hh

end WLMI.Menu

import Rank2.Large.OuterScale
import Rank2.Online.Tab

/-! Compute the outer scale by a descending search. The exponent
3200 is fixed. Each test charges more than 3200 multiplications and
the associated control, even with repeated multiplication. This
one-time linear search is paid by the initial support pass. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
namespace Rank2.Online.Batch
open Large.Batch.Scale

theorem ceil_iff (m t : ℕ) : ⌈root m⌉₊ ≤ t ↔ width m ≤ t^3200 := by
  have hh : root m ^ 3200 = (width m:ℝ) := by
    rw [root,← Real.rpow_mul_natCast (by positivity),
      show (1/3200:ℝ)*(↑(3200:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  rw [Nat.ceil_le]
  constructor
  · intro h
    have he := pow_le_pow_left₀ (show 0 ≤ root m by unfold root; positivity) h 3200
    rw [hh] at he
    exact_mod_cast he
  intro h
  by_contra! hx
  have hp := pow_lt_pow_left₀ hx (Nat.cast_nonneg t) (by decide : (3200:ℕ) ≠ 0)
  rw [hh] at hp
  exact (not_lt_of_ge (show (width m:ℝ) ≤ (t:ℝ)^3200 by exact_mod_cast h)) hp

def descendRoot (w : ℕ) : ℕ → Run ℕ
  | 0 => .step 0 8
  | t+1 =>
    if t^3200 < w then .step (t+1) 8192
    else
      let r := descendRoot w t
      ⟨r.val,r.work+8192,r.peak⟩

theorem descendRoot_ok (m t : ℕ) :
    (descendRoot (width m) t).val = min t ⌈root m⌉₊ ∧
    (descendRoot (width m) t).work ≤ 8192*t+8 ∧
    (descendRoot (width m) t).peak = 0 := by
  induction t with
  | zero => simp [descendRoot,Run.step]
  | succ t ih =>
    have ht := ceil_iff m t
    rw [descendRoot,Nat.mul_succ]
    split
    · have hp : t+1 ≤ ⌈root m⌉₊ := by omega
      rw [min_eq_left hp]
      exact ⟨rfl,show 8192 ≤ 8192*t+8192+8 by omega,rfl⟩
    have hp : ⌈root m⌉₊ ≤ t := by omega
    rw [min_eq_right (hp.trans (Nat.le_succ _))]
    rw [min_eq_right hp] at ih
    exact ⟨ih.1,(Nat.add_le_add_right ih.2.1 _).trans (by omega),ih.2.2⟩

def scale (Q m : ℕ) : Run ℕ :=
  let x := descendRoot (width m) (width m)
  ⟨Q+x.val,x.work+16,x.peak⟩

theorem scale_eq (Q m : ℕ) : (scale Q m).val = size Q m := by
  have hn : ⌈root m⌉₊ ≤ width m := (ceil_iff m _).mpr (Nat.le_self_pow (by decide) _)
  simp only [scale,size,(descendRoot_ok m _).1,min_eq_right hn]

theorem scale_work (Q m : ℕ) : (scale Q m).work ≤ listCost 32 m := by
  have h := (descendRoot_ok m (width m)).2.1
  have hl := Nat.mul_le_mul_right (m+1) (show 2 ≤ limit m by unfold limit;omega)
  simp only [scale,listCost,Nat.mul_assoc 512]
  unfold width at h ⊢
  omega

theorem scale_peak (Q m : ℕ) : (scale Q m).peak=0 :=
  (descendRoot_ok m _).2.2

end Rank2.Online.Batch

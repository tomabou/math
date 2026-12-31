import Rank2.Forest.Scale
import Rank2.Forest.Chunks

/-! Uniform cost envelopes. Strip replication needs no rounding of
logarithms of individual problem sizes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Stripe
open Matrix MM Run
open OAI.LinearAlgebra.MatrixExponent

variable {m b d w H k n s : ℕ} {x y z e : ℝ}

structure Envelope (m b d w H : ℕ) : Prop extends Full m b d w H, Budget m b d w

def steps (d s : ℕ) := s/d + 1

theorem steps_bound (d s : ℕ) : steps d s * d ≤ s + d := by
  unfold steps
  rw [Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self s d) _

theorem Envelope.dynamic (h : Envelope m b d w H) (hd : 0 < d) (s : ℕ) :
    Full m b s (77*steps d s*w) (H+s+1) := by
  have hs := (Thin.split_bound d s hd).trans_eq (Nat.mul_comm ..)
  have ht := Nat.div_le_self s d
  exact ((h.toFull.replicate h.toBudget (k := steps d s) (Nat.succ_pos _)).shrink
    le_rfl le_rfl hs).weaken (by ring_nf; omega) (by unfold steps; omega)

theorem Envelope.inflate (h : Envelope m b d w H) (hk : 0 < k) :
    Envelope (k*m) (k*b) (k*d) (229*(k^3)*w) (H+3*k) := by
  have hs := (((h.toBudget.inflate hk).roll.inflate hk).roll.inflate hk).roll
  have he : k*(k*(k*w)) ≤ 229*(k^3)*w := by ring_nf; omega
  refine ⟨(h.toFull.inflate h.toBudget hk).weaken (by ring_nf; omega) (by omega),?_⟩
  exact ⟨hs.pos.trans_le he,hs.large.trans he,hs.middle.trans he,hs.narrow.trans he,
    hs.outer.trans he,hs.left.trans he,hs.right.trans he⟩

theorem side_pos (hn : 0 < n) (x : ℝ) : 0 < side n x :=
  Rectangle.side_pos hn x

theorem side_mono (hn : 0 < n) (h : x ≤ y) : side n x ≤ side n y :=
  Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h)

theorem side_lo (n : ℕ) (x : ℝ) : (n:ℝ)^x ≤ side n x := Nat.le_ceil _

theorem side_hi (hn : 0 < n) (hx : 0 ≤ x) : (side n x:ℝ) ≤ 2*(n:ℝ)^x := by
  have h₁ : (side n x:ℝ) < (n:ℝ)^x+1 := Nat.ceil_lt_add_one (by positivity)
  have h₂ := Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast hn) hx
  linarith

@[simp] theorem side_one (n : ℕ) : side n 1 = n := by simp [side]

theorem area_hi (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y ≤ e) :
    (side n x:ℝ)*side n y ≤ 4*(n:ℝ)^e := by
  calc
    _ ≤ 2*(n:ℝ)^x * (2*(n:ℝ)^y) := mul_le_mul (side_hi hn hx) (side_hi hn hy)
      (by positivity) (by positivity)
    _ = 4*(n:ℝ)^(x+y) := by rw [Real.rpow_add (by positivity)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) he) (by norm_num)

theorem as_boxes (h : MM.Speed x y z e) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n →
      Box (side n x) (side n y) (side n z) ⌊D*(n:ℝ)^e⌋₊ (D*n) := by
  obtain ⟨D,hd,h⟩ := h
  refine ⟨D,hd,?_⟩
  intro n hn I J T _ _ _ hi hj ht
  obtain ⟨p,w,hp,hw⟩ := h n hn I J T hi hj ht
  exact ⟨p,hp.weaken (Nat.le_floor hw) le_rfl⟩

end Rank2.Forest.Stripe

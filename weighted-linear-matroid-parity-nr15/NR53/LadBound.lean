import NR53.LadComplete

/-! When the initialization and the sweep are composed, the initial
cursor charge cancels. The result holds for arbitrary rectangular sizes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder
open UMP.Root UMP.Root.UnitStep UMP.Root.UnitStep.Stack

section
variable {F V : Type} [Field F] [DecidableEq F]
namespace Scheme
variable {D : Scheme V} {k m b t : ℕ} {y z : Rack F}

section
variable {u : Initial F} {M : Matrix V V F} {qs : List (D.Center k)}
  {r : D.Log F k} {s : ℝ}

def tariff (D : Scheme V) (s : ℝ) (b k w q v : ℕ) : ℝ :=
  (w:ℝ) + 2 + D.side b k * (2*b+1:ℝ) + q + 20*(2*b+1:ℝ)*v + D.peak s b k

theorem Input.first_cost (v : D.Input k b u M qs) (s : ℝ) :
    work s (start u.1.1.2 u.2) u.1.1.1 ≤
      1 + D.side b k * (2*b+1:ℝ) + spent s b k (boot u).2.2 := by
  have g := (prices_eq (s := s) (b := b) v.raw.size).1
  rw [v.dims,work_eq]
  simp only [boot,v.dims,spent,start,Bool.false_eq_true,↓reduceIte,Nat.cast_zero,zero_mul,
    zero_add,add_zero,g]
  have l : 0 ≤ cursor u.2 k*(2*b+1:ℝ) :=
    mul_nonneg (cursor_nonneg ..) (by positivity)
  linarith

theorem Input.last_cost (v : D.Input k b u M qs) (a : D.Proof k M qs r) (s : ℝ) :
    traceCost s (boot u) + spent s b k (boot u).2.2 ≤
       1 + (qs.length:ℝ) + 20*(2*b+1:ℝ)*r.visits + D.peak s b k := by
  have f := v.finish (s := s) a
  obtain ⟨x,c,h⟩ := f.endAt
  have bound := spent_le (s := s) h.counters h.data
  have e := f.fee
  have t : (boot u).1 = (k,b) := v.dims
  unfold Metered debit at e
  simp only [t,Nat.cast_zero,chargeAt,Finset.range_zero,Finset.sum_empty] at e
  have zero : calcAt (boot u) 0 = (boot u).2.2 := rfl
  rw [zero] at e
  rw [v.length]
  unfold traceCost chargeAt
  change _ ≤ 1 + ((boot u).2.1.1:ℝ) + _ + _
  linarith

theorem Input.effort_le (v : D.Input k b u M qs) (a : D.Proof k M qs r) (s : ℝ) :
    effort s u ≤ D.tariff s b k u.1.2.1 qs.length r.visits := by
  unfold effort tariff
  linarith [v.first_cost s,v.last_cost a s]

end

/-! Padding does not put a factor depending on the large column count
inside a real power. Every small dimension is at most six row counts. -/
section
open Finset
variable {r N n w q v : ℕ} {δ : ℝ}

structure Bound (D : Scheme V) (b k r N : ℕ) : Prop where
  pos : 0 < b
  sq : b*b ≤ r
  wide : r ≤ N
  edge : D.side b k ≤ 32*N
  cells : D.area k ≤ 30*(N:ℝ)*r
  short : ∀ i < k, min (D.width i) (D.width (i+1)) ≤ 6*r

theorem pad_area (b n w : ℕ) :
    small b n w * large b n w ≤ n*w + 2*(b*b)*(large b n w + 1) := by
  have u : small b n w ≤ large b n w := by unfold small large;omega
  rcases le_total (min n w) (b*b) with h|h
  · rw [show small b n w = b*b by unfold small;omega];nlinarith
  · rcases le_total (max n w) (2*(b*b)) with g|g
    · rw [show large b n w = 2*(b*b) by unfold large;omega]
      have l : small b n w ≤ 2*(b*b) := by unfold small;omega
      nlinarith
    · rw [show small b n w = min n w by unfold small;omega,
        show large b n w = max n w by unfold large;omega]
      rcases le_total n w with a|a
      · rw [min_eq_left a,max_eq_right a];omega
      · rw [min_eq_right a,max_eq_left a,mul_comm w n];omega

theorem one_panel (h : min n w ≤ 6*r) (p : 0 < b) (g : b*b ≤ r) (z : 0 ≤ δ) :
    wideTime (2+δ) (small b n w) (large b n w) ≤
      ((n:ℝ)*w + 2*((b:ℝ)*b)*(large b n w+1:ℝ))*(6*(r:ℝ))^δ := by
  have h₁ : (small b n w:ℝ) ≤ 6*(r:ℝ) := by
    exact_mod_cast (show small b n w ≤ 6*r by unfold small;omega)
  have h₂ := Real.rpow_le_rpow (Nat.cast_nonneg _) h₁ z
  have h₃ := (room n w p).1
  unfold wideTime
  rw [show 2+δ-1 = 1+δ by ring,Real.rpow_add (by positivity),Real.rpow_one,mul_right_comm]
  apply mul_le_mul _ h₂ (by positivity) (by positivity)
  exact_mod_cast pad_area b n w

theorem Bound.products (h : D.Bound b k r N) (z : 0 ≤ δ) :
    D.productBill (2+δ) b k ≤ 94*(N:ℝ)*r*(6*(r:ℝ))^δ := by
  have f : D.productBill (2+δ) b k ≤
      (D.area k + 2*((b:ℝ)*b)*D.side b k)*(6*(r:ℝ))^δ := by
    unfold area side
    rw [mul_sum,← sum_add_distrib,sum_mul]
    apply sum_le_sum
    intro i hi
    exact one_panel (h.short i (mem_range.mp hi)) h.pos h.sq z
  have br : (b:ℝ)*b ≤ r := by exact_mod_cast h.sq
  have e := mul_le_mul br h.edge (D.side_nonneg ..) (by positivity)
  exact f.trans (mul_le_mul_of_nonneg_right (by nlinarith [h.cells]) (by positivity))

/-! Arithmetic bound in terms of the actual row count and span. All
powers with exponent δ are on the row count. -/
set_option maxHeartbeats 500000 in
theorem Bound.cost (h : D.Bound b k r N) (z : 0 ≤ δ)
    (w₀ : w ≤ 32*N) (q₀ : q ≤ 32*N) (v₀ : v ≤ 324*N*r) :
    D.tariff (2+δ) b k w q v ≤
      (20000 + 94*(6:ℝ)^δ) * ((b:ℝ)*r^(1+δ)*(N:ℝ)) := by
  have B : 1 ≤ (b:ℝ) := by exact_mod_cast h.pos
  have C : (b:ℝ)*b ≤ r := by exact_mod_cast h.sq
  have R : 1 ≤ (r:ℝ) := (one_le_mul_of_one_le_of_one_le B B).trans C
  have H : (r:ℝ) ≤ N := by exact_mod_cast h.wide
  have W : (w:ℝ) ≤ 32*N := by exact_mod_cast w₀
  have Q : (q:ℝ) ≤ 32*N := by exact_mod_cast q₀
  have V : (v:ℝ) ≤ 324*(N:ℝ)*r := by exact_mod_cast v₀
  have bb : 2*(b:ℝ)+1 ≤ 3*b := by linarith
  have e : D.side b k*(2*b+1:ℝ) ≤ 32*N*(3*(b:ℝ)) :=
    mul_le_mul h.edge bb (by positivity) (by positivity)
  have l : (b:ℝ)*b*(D.side b k*(2*b+1:ℝ)) ≤ (r:ℝ)*(32*N*(3*(b:ℝ))) :=
    mul_le_mul C e (mul_nonneg (D.side_nonneg ..) (by positivity)) (by positivity)
  have pa := mul_le_mul h.cells bb (by positivity) (by positivity)
  have f := mul_le_mul (mul_le_mul_of_nonneg_left bb (by norm_num : (0:ℝ) ≤ 20))
    V (by positivity) (by positivity)
  have g := mul_le_mul_of_nonneg_left (h.products z) (Nat.cast_nonneg (α := ℝ) b)
  have a : (N:ℝ) ≤ (b:ℝ)*N := le_mul_of_one_le_left (by positivity) B
  have t : (b:ℝ)*N ≤ (b:ℝ)*N*r := le_mul_of_one_le_right (by positivity) R
  have y : (b:ℝ)*N*r ≤ b*N*r*(r:ℝ)^δ :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow R z)
  have pos : (0:ℝ) < r := by linarith
  rw [Real.mul_rpow (by norm_num) (by positivity)] at g
  rw [Real.rpow_add pos,Real.rpow_one]
  unfold tariff peak
  linarith only [C,R,H,W,Q,a,t,y,e,l,pa,f,g]

/-! Total padded side length. Each internal band is the upper side
of one rectangle and the lower side of the next. -/
def totalWidth (D : Scheme V) (k : ℕ) := ∑ i ∈ range k, D.width (i+1)

theorem total_shift (D : Scheme V) (k : ℕ) :
    (∑ i ∈ range k, D.width i) + D.width k = D.width 0 + D.totalWidth k := by
  unfold totalWidth
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ,ih];omega

theorem sum_edges (D : Scheme V) (k b : ℕ) :
    (∑ i ∈ range k, (large b (D.width i) (D.width (i+1))+1)) ≤
      k*(2*(b*b)+1) + D.width 0 + 2*(D.totalWidth k) := by
  calc
    _ ≤ ∑ i ∈ range k, (2*(b*b)+1+D.width i+D.width (i+1)) := by
      apply sum_le_sum
      intro i hi;unfold large;omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul]
      have e := D.total_shift k
      unfold totalWidth at *
      omega

theorem side_le (g : k*(b*b) ≤ r) (p : 0 < b) (l : r ≤ N) (w : D.width 0 ≤ r)
    (v : D.totalWidth k ≤ 6*r+5*N) : D.side b k ≤ 32*N := by
  have z : 1 ≤ b*b := by nlinarith
  have e : k ≤ k*(b*b) := by nlinarith
  have h := D.sum_edges k b
  rw [Nat.mul_add,← Nat.mul_assoc k 2,Nat.mul_comm k 2,Nat.mul_assoc 2 k,Nat.mul_one] at h
  have hc : (∑ i ∈ range k, (large b (D.width i) (D.width (i+1))+1)) ≤ 32*N := by omega
  unfold side
  exact_mod_cast hc

theorem bound_width (l : r ≤ N) (w : D.width 0 ≤ r)
    (v : D.totalWidth k ≤ 6*r+5*N) (j : ℕ) (hj : j ≤ k) :
    D.width j ≤ 12*N := by
  cases j with
  | zero => omega
  | succ j =>
    have u : D.width (j+1) ≤ D.totalWidth k :=
      single_le_sum (f := fun t => D.width (t+1)) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (show j < k by omega))
    omega

end

end Scheme
end

/-! One compiled sweep works at arbitrary depth, including empty
layers. Its time is proportional to the block width times one rectangular
pass, once the original panels and central order are supplied. -/
section
variable {F R J T S : Type} [Field F] [DecidableEq F]
  {X : Type} {I : Type*} {U : I → ℝ}
variable {k i b t n w : ℕ} {s : ℝ}

structure Sized (u : Initial F) (r N : ℕ) : Prop where
  certificate : ∃ (V : Type) (D : Scheme V) (k : ℕ) (M : Matrix V V F)
    (qs : List (D.Center k)) (a : D.Log F k),
    D.Input k u.1.1.2 u M qs ∧ D.Proof k M qs a ∧ D.Bound u.1.1.2 k r N ∧
      u.1.2.1 ≤ 32*N ∧ qs.length ≤ 32*N ∧ a.visits ≤ 324*N*r

variable {r N : ℕ} {δ : ℝ} {u : Initial F}

theorem Sized.ready (h : Sized u r N) : Ready u := by
  obtain ⟨_,_,_,_,_,_,a,e,_⟩ := h.certificate
  exact a.ready e

theorem Sized.cost (h : Sized u r N) (z : 0 ≤ δ) :
    effort (2+δ) u ≤ (20000 + 94*(6:ℝ)^δ)*((u.1.1.2:ℝ)*r^(1+δ)*(N:ℝ)) := by
  obtain ⟨_,_,_,_,_,_,a,e,b,w,q,v⟩ := h.certificate
  exact (a.effort_le e _).trans (b.cost z w q v)

theorem sized_run (z : 0 < δ) (x : I → Initial F) (r N : I → ℕ)
    (h : ∀ i, Sized (x i) (r i) (N i)) :
    Paid F x (fun i => run (x i))
      (fun i => ((x i).1.1.2:ℝ)*(r i)^(1+δ)*(N i:ℝ)) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (20000 + 94*(6:ℝ)^δ)
  exact (paid_run (thin_product F δ z) (by linarith) x (fun i => (h i).ready)).grow c
    (fun i => ((h i).cost z.le).trans (mul_le_mul_of_nonneg_right hc.le (by positivity)))

end

end NR53.Ladder

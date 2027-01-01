import WLMI.Circuits.FamilyLaunch

/-! # Generated separation retains the mesh gain -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

variable {I : Type} [Fintype I] [Nonempty I] {φ : I → Bool} {M N : Shape ℤ}
  {m c t : ℕ} {r : Bool}

variable {U V : Shape ℤ}

theorem refund (G : Mesh m c r) (hm : 1 ≤ m) (hc : 1 ≤ c) :
    Moves (sh r (gains G)*cc G.u) (sh r (fun n => m^n)*dd (err G)) := by
  cases r
  · have h := Moves.restrictC (G.out_exp.mul (G.uk.expo hc)) (Expo.grow m)
      (Pos.grow hm) (by simpa using G.gain)
    rw [cc_mul G.out_exp (G.uk.expo hc) G.out_pos G.up] at h
    change Moves _ (cc (fun n => m^n)*dd (fun _ => 1))
    rw [dd_one,mul_one]; exact h
  · have h := Moves.restrictB G.out_exp ((Expo.grow m).mul (G.uk.expo hc))
      (G.copy_pos hm) (by simpa [gains] using G.gain)
    rw [bb_mul (Expo.grow m) (G.uk.expo hc) (Pos.grow hm) G.up] at h
    have k := (Moves.id (bb (fun n => m^n))).mul (Moves.copy G.u)
    rw [←mul_assoc] at k
    exact (h.mul (Moves.id (cc G.u))).chain k

theorem refill (φ : I → Bool) :
    Moves (dd (blocks φ)*dd toll) (dd (fun n => (count I^2)^n)) := by
  have hp : 1 ≤ count I ^ 2 := Nat.one_le_pow _ _ Fintype.card_pos
  rw [← dd_mul (blocks_max φ) toll_poly.expo (blocks_pos φ) toll_pos]
  exact Moves.restrictD ((blocks_max φ).mul toll_poly.expo) (Expo.grow (count I^2))
    (Pos.grow hp) (Eventually.of_forall (labels_lo φ))

theorem pay (G : Mesh m c r) (hm : 1 ≤ m) (hc : 1 ≤ c) :
    Moves (dd (copies G)*dd (scale G)) (dd (nGrid G)) := by
  have hs : Pos (scale G) := (Pos.const (show 1 ≤ 2 by decide)).mul G.ap
  rw [← dd_mul (G.copy_exp hc) (((Poly.const 2).mul G.aph).expo) (G.copy_pos hm) hs]
  exact Moves.restrictD ((G.copy_exp hc).mul (((Poly.const 2).mul G.aph).expo))
    G.bill_exp G.bill_pos G.bill

theorem split_moves (G : Mesh (count I ^ 2) c r) (hc : 1 ≤ c) (h : Split r φ U V t) :
    Moves (powers U * dd (copies G) * dd (fun n => scale G n*qGrid G n*toll n) * cc G.u)
      (powers (V*shared r (count I ^ 2)) * dd (copies G)) := by
  have hm : 1 ≤ count I^2 := Nat.one_le_pow _ _ Fintype.card_pos
  have hs : Pos (scale G) := (Pos.const (show 1 ≤ 2 by decide)).mul G.ap
  have es : Expo (scale G) := ((Poly.const 2).mul G.aph).expo
  have ee : Expo (err G) := by
    cases r
    · exact Expo.const 1
    · exact G.uk.expo hc
  have ht := Moves.id (dd toll * cc G.u)
  have h₁ := ((Moves.id (powers U * dd (qGrid G))).mul (pay G hm hc)).mul ht
  have h₂ := (launch G h).mul ht
  have h₃ := ((Moves.id (powers V)).mul (refill φ)).mul (refund G hm hc)
  rw [dd_mul (es.mul G.qp.expo) toll_poly.expo (hs.mul G.positive) toll_pos,
    dd_mul es G.qp.expo hs G.positive,powers_mul,powers_shared r hm,
    dd_mul (Expo.grow _) ee (Pos.grow hm) G.err_pos]
  refine (h₁.chain ((h₂.adjust ?_ rfl).chain (h₃.adjust ?_ rfl))).adjust ?_ ?_
  · ac_rfl
  · ac_rfl
  · rw [dd_mul (Expo.grow _) ee (Pos.grow hm) G.err_pos]; ac_rfl
  · ac_rfl

theorem arrow_split (h : Split r φ U V t) : Arrow U (V*shared r (count I ^ 2)) := by
  intro d hd
  have hm : 1 ≤ count I ^ 2 := Nat.one_le_pow _ _ Fintype.card_pos
  obtain ⟨G⟩ := mesh hm hd r
  have hs : Pos (scale G) := (Pos.const (show 1 ≤ 2 by decide)).mul G.ap
  refine ⟨_,_,_,G.copy_pos hm,G.copy_exp hd,(hs.mul G.positive).mul toll_pos,
    ((((Poly.const 2).mul G.aph).mul G.qp).mul toll_poly),G.up,G.uk,?_⟩
  have proof := (split_moves G hd h).mul
    (Moves.id (aa (copies G) * bb (copies G) * cc (copies G)))
  unfold hh
  apply proof.adjust <;> ac_rfl

end WLMI.Design
end

/-! # Exchange steps admitting uniform coordinate programs -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

variable {l m n h t u v d j k r : ℕ}
variable {a b c e : ℕ}

theorem right_start (a b : ℕ) :
    Arrow (D ((2*(a+b+1))^2)) (right a b * B (2^2)) := by
  have h := arrow_split (Start.step a b)
  rw [count,Fintype.card_bool] at h; exact h

theorem left_start (a b : ℕ) :
    Arrow (D ((2*(a+b+1))^2)) (left a b * A (2^2)) := by
  have h := (right_start b a).swap
  rw [flip_D,Shape.flip_mul,left_right,flip_B,add_comm b a] at h; exact h

namespace Pack
open Weave.Pack
theorem blow (a b d : ℕ) (r : Bool) (hr : r=true → d=a+b) :
    Arrow (result r a (b+1) (d+1) * shared r ((a+b+d+2)^2))
      (result r a b d * shared r ((a+b+d+4)^2)) := by
  have h := arrow_split (squeeze (a:=a) (b:=b) (d:=d) (c:=a+b+d+2) rfl r hr)
  simp only [count,Fintype.card_option,Fintype.card_fin] at h
  exact h

end Pack

theorem right_shrink (a b : ℕ) :
    Arrow (right a (b+1) * B ((a+b+1)^2)) (right a b * B ((a+b+2)^2)) := by
  apply Arrow.cancelB (a:=4) (by decide)
  have h := Pack.blow a b (a+b) true (fun _ => rfl)
  rw [show (a+b+(a+b)+2)^2 = (a+b+1)^2 * 4 by ring,
      show (a+b+(a+b)+4)^2 = (a+b+2)^2 * 4 by ring] at h
  rw [mul_assoc,mul_assoc (right a b),← B_mul (Nat.one_le_pow _ _ (by omega)) (by decide),
    ← B_mul (Nat.one_le_pow _ _ (by omega)) (by decide)]
  rw [right,show a+(b+1)=a+b+1 by omega]
  exact h

theorem left_shrink (a b : ℕ) :
    Arrow (left (a+1) b * A ((a+b+1)^2)) (left a b * A ((a+b+2)^2)) := by
  have h := (right_shrink b a).swap
  rw [Shape.flip_mul,Shape.flip_mul,left_right,left_right,flip_B,flip_B,add_comm b a] at h
  exact h

variable {P Q S T U V : Shape ℤ}
def Cancel (T : Shape ℤ) := ∀ {P Q : Shape ℤ}, Arrow (P*T) (Q*T) → Arrow P Q
theorem Cancel.C (hn : 1 ≤ n) : Cancel (C n) := by intro P Q h; exact Arrow.cancelC hn h
theorem Cancel.A (hn : 1 ≤ n) : Cancel (A n) := by intro P Q h; exact Arrow.cancelA hn h
theorem Cancel.B (hn : 1 ≤ n) : Cancel (B n) := by intro P Q h; exact Arrow.cancelB hn h
theorem Cancel.mul (a : Cancel S) (b : Cancel T) : Cancel (S*T) := by
  intro P Q h
  rw [← mul_assoc,← mul_assoc] at h
  exact a (b h)

theorem Arrow.bridge (h : Arrow (P*T) (Q*U)) (f : Arrow (Q*S) (V*T)) (k : Cancel T) :
    Arrow (P*S) (V*U) := by
  apply k
  apply Arrow.chain (A₂:=Q*S*U)
  · convert h.mul (Arrow.id S) using 1 <;> ac_rfl
  · convert f.mul (Arrow.id U) using 1; ac_rfl

theorem Arrow.reduceC (hm : 1 ≤ m) (hle : m ≤ n) : Arrow (C n) (C m) := by
  apply Arrow.direct
  rw [powers_C (hm.trans hle),powers_C hm]
  exact Moves.restrictC (Expo.grow n) (Expo.grow m) (Pos.grow hm)
    (Eventually.of_forall fun _ => Nat.pow_le_pow_left hle _)

theorem Arrow.gain (h : Arrow (P*C m) (Q*C n)) (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hle : m*b ≤ n*a) : Arrow (P*C a) (Q*C b) := by
  apply Arrow.cancelC hm
  rw [mul_right_comm P]
  apply Arrow.chain (h.mul (Arrow.id (C a)))
  have hn : 1 ≤ n := by
    by_contra! e
    rw [show n=0 by omega,zero_mul] at hle
    exact (Nat.mul_pos hm hb).not_ge hle
  rw [mul_assoc,mul_assoc,← C_mul hn ha,← C_mul hb hm]
  rw [mul_comm b m]
  exact (Arrow.id Q).mul (Arrow.reduceC (Nat.mul_pos hm hb) hle)

def pair (u v s : ℕ) := Mid u s * (Mid v s).flip

open Weave.Pack in
theorem Pack.result_x (u v s : ℕ) : result false s v u = pair u v s := by
  have m : shape (middle s u : Tri ℤ) = Mid u s := congr_shape (mid_iso s u)
  have n : shape (ordinary s v : Tri ℤ) = (Mid v s).flip := congr_shape (mid_iso s v).flip
  change shape (ordinary s v : Tri ℤ) * shape (middle s u) = _
  rw [m,n,mul_comm]; rfl

theorem cross_step (u v s : ℕ) :
    Arrow (pair (u+1) (v+1) s * C ((s+v+u+2)^2))
      (pair u v s * C ((s+v+u+4)^2)) := by
  have h := Pack.blow s v u false (by simp)
  rw [Pack.result_x,Pack.result_x] at h
  exact h

theorem cross_steps (u v s k : ℕ) :
    Arrow (pair (u+k) (v+k) s * C ((s+v+u+2)^2))
      (pair u v s * C ((s+v+u+2+2*k)^2)) := by
  induction k with
  | zero => simp only [add_zero,mul_zero]; exact Arrow.id _
  | succ k ih =>
    have h := cross_step (u+k) (v+k) s
    rw [show s+(v+k)+(u+k)+2 = s+v+u+2+2*k by omega,
        show s+(v+k)+(u+k)+4 = s+v+u+2+2*(k+1) by omega] at h
    exact h.bridge ih (Cancel.C (Nat.one_le_pow _ _ (by omega)))

theorem exchange (a b k : ℕ) :
    Arrow (left a (b+k) * right (a+k) b * C ((2*(a+b+k+1)-k)^2))
      (left (a+k) b * right a (b+k) * C ((2*(a+b+k+1)+k)^2)) := by
  have h := (cross_steps a b (a+b+k) k).mul (Arrow.id (O a (b+k) * O (a+k) b))
  rw [show 2*(a+b+k+1)-k = a+b+k+b+a+2 by omega,
      show 2*(a+b+k+1)+k = a+b+k+b+a+2+2*k by omega]
  unfold pair at h
  unfold left right
  rw [show a+(b+k)=a+b+k by omega,show a+k+b=a+b+k by omega]
  convert h using 1 <;> ac_rfl

end WLMI.Design
end

/-! # Shortening the generated paths -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

variable {l m n h t u v d j k r : ℕ}
variable {a b c e : ℕ}

namespace Cycle

def back (r i m : ℕ) := min i m + (m - (i+r))

theorem step (r i m : ℕ) : back r (i+1) (m+1) = back r i m + 1 := by
  unfold back; omega

theorem short (r i m : ℕ) : back r i m ≤ m := by
  unfold back; omega

def west (a b r m i : ℕ) := left (a+back r i m) (b+(m-back r i m))
def east (a b t m i : ℕ) := right (a+(m-back t i m)) (b+back t i m)
def line (t : ℕ) (f : ℕ → Shape ℤ) := ∏ i ∈ range t, f (i+1)
def last (t : ℕ) (f : ℕ → Shape ℤ) := ∏ i ∈ range t, f i
def path (t r a b m : ℕ) := line t (west a b r m) * line r (east a b t m)
def lower (t r a b m : ℕ) := last t (west a b r m) * last r (east a b t m)
def axes (t r s : ℕ) : Shape ℤ := A (s^(2*t)) * B (s^(2*r))
def bothSides (t r a b : ℕ) := left a b ^ t * right a b ^ r

theorem constant {f : ℕ → Shape ℤ} {P : Shape ℤ} (h : ∀ i < t, f (i+1) = P) :
    line t f = P^t := by
  unfold line
  rw [prod_congr (s₂:=range t) (g:=fun _ => P) rfl
    (fun i hi => h i (mem_range.mp hi)),prod_const,card_range]

theorem begin_path (t r a b : ℕ) : path t r a b (t+r) = bothSides t r (a+t) (b+r) := by
  apply congrArg₂ (· * ·)
  · apply constant; intro i hi
    unfold west back
    congr 1 <;> omega
  · apply constant; intro i hi
    unfold east back
    congr 1 <;> omega

theorem end_path (t r a b : ℕ) : path t r a b 0 = bothSides t r a b := by
  apply congrArg₂ (· * ·)
  · apply constant; intro i hi; simp [west,back]
  · apply constant; intro i hi; simp [east,back]

theorem line_arrow {f : ℕ → Shape ℤ} {P Q : Shape ℤ}
    (h : ℕ → Shape ℤ)
    (g : ∀ i, Arrow (f (i+1) * P) (h i * Q)) (t : ℕ) :
    Arrow (line t f * P^t) (last t h * Q^t) := by
  induction t with
  | zero =>
    simp only [line,last,range_zero,prod_empty,pow_zero]; exact Arrow.id _
  | succ t ih =>
    simp only [line,last,prod_range_succ,pow_succ] at ih ⊢
    convert ih.mul (g t) using 1 <;> ac_rfl

theorem west_step (a b r m i : ℕ) :
    Arrow (west a b r (m+1) (i+1) * A ((a+b+m+1)^2))
      (west a b r m i * A ((a+b+m+2)^2)) := by
  have h := short r i m
  unfold west
  rw [step,show m+1-(back r i m+1)=m-back r i m by omega,
    show a+b+m = a+back r i m+(b+(m-back r i m)) by omega]
  exact left_shrink _ _

theorem east_step (a b t m i : ℕ) :
    Arrow (east a b t (m+1) (i+1) * B ((a+b+m+1)^2))
      (east a b t m i * B ((a+b+m+2)^2)) := by
  have h := short t i m
  unfold east
  rw [step,show m+1-(back t i m+1)=m-back t i m by omega,
    show a+b+m = a+(m-back t i m)+(b+back t i m) by omega]
  exact right_shrink _ _

theorem move (t r a b m : ℕ) :
    Arrow (path t r a b (m+1) * axes t r (a+b+m+1))
      (lower t r a b m * axes t r (a+b+m+2)) := by
  have f := line_arrow _ (west_step a b r m) t
  have g := line_arrow _ (east_step a b t m) r
  rw [A_pow (Nat.one_le_pow _ _ (by omega)),A_pow (Nat.one_le_pow _ _ (by omega)),
    ← pow_mul,← pow_mul] at f
  rw [B_pow (Nat.one_le_pow _ _ (by omega)),B_pow (Nat.one_le_pow _ _ (by omega)),
    ← pow_mul,← pow_mul] at g
  unfold path lower axes
  convert f.mul g using 1 <;> ac_rfl

def gap (t r m : ℕ) := min t m - (m-r)

theorem gap_le (t r m : ℕ) : gap t r m ≤ m := by unfold gap; omega

theorem shaft (t r a b m : ℕ) (hm : m ≤ t+r) :
    Arrow (west a b r m 0 * east a b t m 0 * C ((2*(a+b+m+1)-gap t r m)^2))
      (west a b r m t * east a b t m r * C ((2*(a+b+m+1)+gap t r m)^2)) := by
  have h := exchange (a+(m-r)) (b+(m-t)) (gap t r m)
  have e : a+(m-r)+(b+(m-t))+gap t r m = a+b+m := by unfold gap; omega
  rw [e] at h
  unfold west east
  rw [show back r 0 m = m-r by unfold back; omega,show back t 0 m = m-t by unfold back; omega,
    show b+(m-(m-r)) = b+(m-t)+gap t r m by unfold gap; omega,
    show a+(m-(m-t)) = a+(m-r)+gap t r m by unfold gap; omega,
    show back r t m = m-(m-t) by unfold back; omega,
    show back t r m = m-(m-r) by unfold back; omega,
    show m-(m-(m-t)) = m-t by omega,show m-(m-(m-r))=m-r by omega,
    show b+(m-(m-r)) = b+(m-t)+gap t r m by unfold gap; omega,
    show a+(m-(m-t)) = a+(m-r)+gap t r m by unfold gap; omega]
  exact h

theorem remain (ht : 1 ≤ t) (f : ℕ → Shape ℤ) :
    last t f = f 0 * line (t-1) f ∧ line t f = f t * line (t-1) f := by
  cases t with
  | zero => omega
  | succ t =>
    unfold last line
    rw [prod_range_succ',prod_range_succ (fun i => f (i+1)) t]
    simp only [Nat.add_sub_cancel,mul_comm,and_self]

theorem turn (ht : 1 ≤ t) (hr : 1 ≤ r) (a b : ℕ) (hm : m ≤ t+r) :
    Arrow (lower t r a b m * C ((2*(a+b+m+1)-gap t r m)^2))
      (path t r a b m * C ((2*(a+b+m+1)+gap t r m)^2)) := by
  have f := remain ht (west a b r m)
  have g := remain hr (east a b t m)
  have h := (shaft t r a b m hm).mul
    (Arrow.id (line (t-1) (west a b r m) * line (r-1) (east a b t m)))
  rw [lower,path,f.1,f.2,g.1,g.2]
  convert h using 1 <;> ac_rfl

def total (t r m : ℕ) := ∑ i ∈ range m, gap t r i

theorem total_step (t r m : ℕ) : total t r (m+1) = total t r m + gap t r m :=
  sum_range_succ _ _

theorem total_sum (t r : ℕ) : total t r (t+r) = t*r := by
  have g (m : ℕ) (hm : m ≤ t+r) :
      total t r m + (∑ i ∈ range m, (i-t)) + (∑ i ∈ range m, (i-r)) = ∑ i ∈ range m, i := by
    unfold total
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold gap; omega
  have h (a b : ℕ) : (∑ i ∈ range (a+b), (i-a)) = ∑ i ∈ range b, i := by
    -- Natural subtraction, performed separately on each summand.
    rw [sum_range_add]
    have e : (∑ i ∈ range a, (i-a)) = 0 :=
      sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (mem_range.mp hi).le
    simp [e]
  have e := g (t+r) le_rfl
  rw [h t r,show (∑ i ∈ range (t+r),(i-r)) = ∑ i ∈ range t, i by rw [add_comm t r,h],
    sum_range_add (fun i => i),sum_add_distrib,sum_const,card_range,smul_eq_mul,
    mul_comm r t] at e
  omega

end Cycle
end WLMI.Design
end

import WeightedEdmonds.Compression.FractionFree
import WeightedEdmonds.Compression.Gram

/-
The matrices used for weight compression have a single arbitrary
first row, and a diagonal block with polynomial-bit entries below it.
The row congruence is preserved by every integral row operation.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress

variable {n T : ℕ} {A : Rows n} {a : Weight n}

def start (a : Weight n) (T : ℕ) : Rows n :=
  of fun i j => if i = 0 then Fin.cons (α := fun _ => ℤ) 1 a j
    else if i = j then T else 0

theorem start_top (a : Weight n) (T : ℕ) : start a T 0 0 = 1 := by simp [start]

theorem start_body (a : Weight n) (T : ℕ) (i : Fin n) : start a T 0 i.succ = a i := by
  simp [start]

theorem start_tail (a : Weight n) (T : ℕ) (i : Fin n) (j : J n) :
    start a T i.succ j = if i.succ = j then T else 0 := by
  simp [start]

theorem start_det (a : Weight n) (T : ℕ) : (start a T).det = (T : ℤ)^n := by
  have he : (start a T).submatrix (0 : J n).succAbove Fin.succ =
      diagonal (fun _ : Fin n => (T : ℤ)) := by
    ext i j
    simp [submatrix_apply,start_tail,diagonal_apply]
  rw [det_succ_column_zero,Fin.sum_univ_succ,he,det_diagonal]
  simp [start_top,start_tail]

theorem start_ne (a : Weight n) (ht : 0 < T) : (start a T).det ≠ 0 := by
  rw [start_det]
  exact pow_ne_zero _ (Int.natCast_ne_zero.mpr ht.ne')

theorem start_last (a : Weight n) (T : ℕ) : D (start a T) (n+1) = T^(2*n) := by
  rw [D,vol_last,start_det,← pow_mul,mul_comm n,← Nat.cast_pow,Int.toNat_natCast]

theorem start_box (ha : norm a ≤ T) (ht : 0 < T) : Box (start a T) T := by
  intro i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simpa [start_top] using ht
    | succ j =>
      rw [start_body]
      exact (le_norm a j).trans ha
  | succ i =>
    rw [start_tail]
    split <;> simp

def Within (a : Weight n) (T : ℕ) (A : Rows n) : Prop :=
  ∀ i j, (T:ℤ) ∣ A i 0 * a j - A i j.succ

theorem within_start (a : Weight n) (T : ℕ) : Within a T (start a T) := by
  intro i j
  cases i using Fin.cases with
  | zero => simp [start_top,start_body]
  | succ i =>
    rw [start_tail,start_tail]
    simp only [Fin.succ_ne_zero,if_false]
    split <;> simp

theorem Within.mul (h : Within a T A) (R : Rows n) : Within a T (R*A) := by
  intro i j
  rw [mul_apply,mul_apply,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro l _
  rw [mul_assoc,← mul_sub]
  exact dvd_mul_of_dvd_right (h l j) _

theorem Within.trial (h : Within a T A) (u : Fin n) : Within a T (trial A u) := by
  intro i j
  exact h.mul (shear u.succ (coeffs A (seg n (u.val+1)) (A u.succ)))
    (Equiv.swap u.castSucc u.succ i) j

end RCost.Lattice

end

/-
At each iteration the first failed adjacent test is used, or else
the state is kept unchanged. The finite control is by a fixed
polynomial count, with a stationary suffix if necessary.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress UCost

variable {n T R : ℕ} {A : Rows n} {a : Weight n}

def move (A : Rows n) : Rows n :=
  if h : first n (Bad A) < n then trial A ⟨_,h⟩ else A

def frame (A : Rows n) : ℕ → Rows n
  | 0 => A
  | k+1 => move (frame A k)

theorem move_cases (A : Rows n) :
    (Stable A ∧ move A = A) ∨ ∃ u, Bad A u ∧ move A = trial A u := by
  by_cases h : first n (Bad A) < n
  · exact .inr ⟨⟨_,h⟩,first_ok h,dif_pos h⟩
  · exact .inl ⟨fun u hu => h (first_lt_iff.mpr ⟨u,hu⟩),dif_neg h⟩

theorem move_ne (ha : A.det ≠ 0) : (move A).det ≠ 0 := by
  rcases move_cases A with ⟨_,h⟩|⟨u,_,h⟩
  · rwa [h]
  · rw [h]; exact trial_det ha u

theorem frame_ne (ha : A.det ≠ 0) (k : ℕ) : (frame A k).det ≠ 0 := by
  induction k with
  | zero => exact ha
  | succ k ih => exact move_ne ih

theorem frame_last (A : Rows n) (k : ℕ) : D (frame A k) (n+1) = D A (n+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [frame,← ih]
    rcases move_cases (frame A k) with ⟨_,h⟩|⟨u,_,h⟩
    · rw [h]
    · rw [h,D,D,vol_trial_last]

theorem Within.frame (h : Within a T A) (k : ℕ) : Within a T (frame A k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Lattice.frame]
    rcases move_cases (Lattice.frame A k) with ⟨_,he⟩|⟨u,_,he⟩
    · rwa [he]
    · rw [he]; exact ih.trial u

theorem frame_box (ha : A.det ≠ 0) (h : Box A R) (k : ℕ) :
    Box (frame A k) ((2*(n+1))^k * R) := by
  induction k with
  | zero => simpa [frame] using h
  | succ k ih =>
    rw [frame,pow_succ',mul_assoc]
    rcases move_cases (frame A k) with ⟨_,he⟩|⟨u,_,he⟩
    · rw [he]
      exact fun i j => (ih i j).trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (by decide) (Nat.succ_pos _)))
    · rw [he]
      exact trial_size (frame_ne ha k) ih u

theorem frame_growth (ha : A.det ≠ 0) (k : ℕ) :
    Stable (frame A k) ∨
      4^k * (amounts (frame_ne ha k)).value ≤ 3^k * (amounts ha).value := by
  induction k with
  | zero => right; simp [frame]
  | succ k ih =>
    rcases move_cases (frame A k) with ⟨hs,he⟩|⟨u,hb,he⟩
    · left; rwa [frame,he]
    right
    have hg := ih.resolve_left (fun h => h u hb)
    have hc : 4 * (amounts (frame_ne ha (k+1))).value ≤
        3 * (amounts (frame_ne ha k)).value := by
      have eq : frame A (k+1) = trial (frame A k) u := he
      have hu := contract (frame_ne ha k) hb
      unfold Positive.value amounts
      simp only [eq]
      exact hu
    calc
      _ = 4^k * (4 * (amounts (frame_ne ha (k+1))).value) := by ring
      _ ≤ 4^k * (3 * (amounts (frame_ne ha k)).value) := Nat.mul_le_mul_left _ hc
      _ = 3 * (4^k * (amounts (frame_ne ha k)).value) := by ring
      _ ≤ 3 * (3^k * (amounts ha).value) := Nat.mul_le_mul_left _ hg
      _ = _ := by ring

end RCost.Lattice

end

/-
Explicit polynomial control in the dimension and the bit bound of
the rounded input, including an entry bound for every frame.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress UCost
open Cost (Val nb ib)

variable {n b k T : ℕ} {A : Rows n} {a : Weight n}

def potentialBits (n b : ℕ) := (n+1+b*2)*(n+1)*(n+1)
def steps (n b : ℕ) := 3 * (potentialBits n b + 1)
def entryBits (n b k : ℕ) := (1+(n+1))*k + b

theorem potential_bound (ha : A.det ≠ 0) (h : Box A (2^b)) :
    (amounts ha).value ≤ 2^potentialBits n b := by
  let M := (n+1+b*2)*(n+1)
  have hb : (n+1)*(2^b)^2 ≤ 2^(n+1+b*2) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
  calc
    _ ≤ ∏ _ ∈ Finset.range (n+1), 2^M := by
      apply Finset.prod_le_prod'
      intro k _
      have hc : (seg n (k+1)).card ≤ n+1 := by
        simpa [J] using (seg n (k+1)).card_le_univ
      have hg := volume_bound ha h (seg n (k+1))
      exact hg.trans ((Nat.pow_le_pow_left hb _).trans
        ((Nat.pow_mul ..).ge.trans (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ hc))))
    _ = _ := by simp [potentialBits,M,pow_mul]

theorem frame_stable (ha : A.det ≠ 0) (h : Box A (2^b)) :
    Stable (frame A (steps n b)) := by
  rcases frame_growth ha (steps n b) with hs|hg
  · exact hs
  exfalso
  let s := steps n b
  let d := potentialBits n b
  have hu : 2^(d+1) * 3^s ≤ (4:ℕ)^s := Trace.halves (le_refl _)
  have hl : 4^s ≤ 3^s * (2:ℕ)^d :=
    (Nat.le_mul_of_pos_right _ (amounts (frame_ne ha s)).nonzero).trans
      (hg.trans (Nat.mul_le_mul_left _ (potential_bound ha h)))
  rw [Nat.mul_comm (3^s)] at hl
  exact (not_lt_of_ge (hu.trans hl))
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      (Nat.pow_pos (by decide)))

theorem frame_height (ha : A.det ≠ 0) (h : Box A (2^b)) (k : ℕ) :
    Box (frame A k) (2^entryBits n b k) := by
  have h0 : 2*(n+1) ≤ 2^(1+(n+1)) := by
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  intro i j
  rw [entryBits,pow_add,pow_mul]
  exact (frame_box ha h k i j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h0 _))

theorem short_lead {K : ℕ} (ha : A.det ≠ 0) (hs : Stable A)
    (hw : Within a (threshold n K) A) (hl : D A (n+1) = threshold n K ^ (2*n)) :
    ∃ u : Row a (threshold n K), u.q = A 0 0 ∧ u.Short K := by
  choose y hy using hw 0
  let u : Row a (threshold n K) := ⟨A 0 0,y⟩
  have hu : ∀ j, u.err j = A 0 j.succ := fun j => by
    change A 0 0 * a j - (threshold n K : ℤ) * y j = A 0 j.succ
    rw [← hy j,sub_sub_cancel]
  have hg : (finish ha hs hl).D 1 = u.square := by
    change D A 1 = _
    rw [D,vol_first ha,← cast_norm,Int.toNat_natCast,square,Fin.sum_univ_succ,
      Row.square]
    simp only [hu]
    rfl
  exact ⟨u,rfl,(finish ha hs hl).short_row u hg⟩

end RCost.Lattice

end

/-
The Gram entries, the integer projection coefficients and the
simultaneous rounded coefficients have explicit polynomial bit
bounds independent of the magnitudes of the original weights.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress UCost
open Cost (Val nb ib)
open FractionFree (Size Read detBits)

variable {n b : ℕ} {A : Rows n} {S : Mask n}

def gramBits (n b : ℕ) := n+1+(b+b)
def roundBits (n b : ℕ) := detBits (n+1) (gramBits n b) + 2

theorem gram_cell (h : Box A (2^b)) (i j : J n) :
    (A i ⬝ᵥ A j).natAbs ≤ 2^gramBits n b := by
  unfold dotProduct
  refine (FractionFree.sum_abs_bound _ _).trans ?_
  calc
    _ ≤ ∑ _ : J n, 2^b * 2^b := by
      apply Finset.sum_le_sum
      intro l _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (h i l) (h j l)
    _ = (n+1)*(2^b * 2^b) := by simp [J]
    _ ≤ _ := by
      rw [gramBits,pow_add,pow_add _ b b]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

theorem gram_size (h : Box A (2^b)) (S : Mask n) :
    Size (gram A S) (gramBits n b) := by
  intro i j
  rw [gram,of_apply]
  split
  · exact gram_cell h _ _
  split
  · exact Nat.pow_pos (by decide)
  · simp

theorem rhs_size (h : Box A (2^b)) (S : Mask n) (l i : J n) :
    Size ((gram A S).updateCol i (rhs A S (A l))) (gramBits n b) := by
  intro j k
  by_cases e : k = i
  · subst k
    rw [updateCol_self,rhs]
    split
    · exact gram_cell h _ _
    · simp
  · rw [updateCol_ne e]
    exact gram_size h S _ _

theorem co_bound (h : Box A (2^b)) (S : Mask n) (l i : J n) :
    (co A S (A l) i).natAbs ≤ 2^detBits (n+1) (gramBits n b) := by
  rw [co,cramer_apply]
  exact (rhs_size h S l i).det

theorem rounded_bound (ha : A.det ≠ 0) (h : Box A (2^b)) (S : Mask n) (l i : J n) :
    (coeffs A S (A l) i).natAbs < 2^roundBits n b := by
  let x := co A S (A l) i
  let d := (volume A S).toNat
  have hd : 0 < d := by
    have := volume_pos ha S
    unfold d; omega
  have hx : x.natAbs ≤ 2^detBits (n+1) (gramBits n b) := co_bound h S l i
  have he := nearest_min x 0 hd
  rw [mul_zero,sub_zero] at he
  have hm := Int.natAbs_sub_le x (x - (d:ℤ) * nearest x d)
  rw [sub_sub_cancel,Int.natAbs_mul,Int.natAbs_natCast] at hm
  have hu := (Nat.le_mul_of_pos_left _ hd).trans hm
  have hp : 0 < 2^detBits (n+1) (gramBits n b) := Nat.pow_pos (by decide)
  change (nearest x d).natAbs < _
  rw [roundBits,pow_add]
  omega

end RCost.Lattice

end

/-
Computation of prefix Gram data for the rounded weight matrices.
The matrix dimension remains fixed while the active prefix varies.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress UCost
open Cost (Val nb ib)
open FractionFree (Size Read detBits)

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
    {n b k : X → ℕ} {A : (x : X) → Rows (n x)}
    {i j l : (x : X) → J (n x)} {u : (x : X) → Fin (n x)}

theorem gramBits_cost (hn : N E n) (hb : N E b) :
    N E (fun x => gramBits (n x) (b x)) :=
  (hn.add (.const 1)).add (hb.add hb)

theorem roundBits_cost (hn : N E n) (hb : N E b) :
    N E (fun x => roundBits (n x) (b x)) :=
  (FractionFree.detBits_cost (hn.add (.const 1)) (gramBits_cost hn hb)).add (.const 2)

theorem dot_cost (hn : N E n) (ha : Read E A)
    (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val)) :
    I E (fun x => A x (i x) ⬝ᵥ A x (j x)) := by
  unfold dotProduct
  apply I.sum (hn.add (.const 1))
  intro Y σ D e a h
  exact (ha e _ _ (hi.comp e) h).mul (ha e _ _ (hj.comp e) h)

theorem gram_cost (hn : N E n) (ha : Read E A) (hk : N E k) :
    Read E (fun x => gram (A x) (seg (n x) (k x))) := by
  intro Y σ D e i j hi hj
  simp only [gram,of_apply,mem_seg]
  exact I.branch ((hi.lt (hk.comp e)).and (hj.lt (hk.comp e)))
    (dot_cost (A := fun y => A (σ y)) (hn.comp e) (ha.comp e) hi hj)
    (I.branch (FractionFree.fin_eq hi hj) (.const 1) (.const 0))

theorem vol_cost (hn : N E n) (hb : N E b) (ha : Read E A)
    (hs : ∀ x, Box (A x) (2^b x)) (hk : N E k) :
    I E (fun x => vol (A x) (k x)) :=
  Read.det (A := fun x => gram (A x) (seg (n x) (k x))) (gram_cost hn ha hk) (hn.add (.const 1)) (gramBits_cost hn hb)
    (fun x => gram_size (hs x) _)

theorem rhs_cost (hn : N E n) (ha : Read E A) (hk : N E k)
    (hl : N E (fun x => (l x).val)) (hi : N E (fun x => (i x).val)) :
    Read E (fun x => (gram (A x) (seg (n x) (k x))).updateCol (i x)
      (rhs (A x) (seg (n x) (k x)) (A x (l x)))) := by
  intro Y σ D e j c hj hc
  simp only [updateCol_apply,rhs,mem_seg]
  exact I.branch (FractionFree.fin_eq hc (hi.comp e))
    (I.branch (hj.lt (hk.comp e))
      (dot_cost (A := fun y => A (σ y)) (hn.comp e) (ha.comp e) hj (hl.comp e))
      (.const 0))
    (gram_cost hn ha hk e j c hj hc)
theorem co_cost (hn : N E n) (hb : N E b) (ha : Read E A)
    (hs : ∀ x, Box (A x) (2^b x)) (hk : N E k)
    (hl : N E (fun x => (l x).val)) (hi : N E (fun x => (i x).val)) :
    I E (fun x => co (A x) (seg (n x) (k x)) (A x (l x)) (i x)) := by
  simp only [co,cramer_apply]
  exact Read.det (A := fun x => (gram (A x) (seg (n x) (k x))).updateCol (i x)
    (rhs (A x) (seg (n x) (k x)) (A x (l x)))) (rhs_cost hn ha hk hl hi) (hn.add (.const 1)) (gramBits_cost hn hb)
    (fun x => rhs_size (hs x) _ _ _)

theorem coeff_cost (hn : N E n) (hb : N E b) (ha : Read E A)
    (hs : ∀ x, Box (A x) (2^b x)) (hz : ∀ x, (A x).det ≠ 0) (hk : N E k)
    (hl : N E (fun x => (l x).val)) (hi : N E (fun x => (i x).val)) :
    I E (fun x => coeffs (A x) (seg (n x) (k x)) (A x (l x)) (i x)) := by
  have hd : I E (fun x => (Lattice.D (A x) (k x) : ℤ)) :=
    (vol_cost hn hb ha hs hk).congr fun x => (cast_D (hz x) _).symm
  exact Strong.nearest_cost (co_cost hn hb ha hs hk hl hi)
    (M := fun x => Lattice.D (A x) (k x)) hd
    (fun x => by change 0 < (vol (A x) (k x)).toNat;have := vol_pos (hz x) (k x);omega)
    (roundBits_cost hn hb) (fun x => rounded_bound (hz x) (hs x) _ _ _)

end RCost.Lattice

end

/-
Candidate construction, row transposition, and the adjacent
comparison in the integer arithmetic model.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress UCost
open Cost (Val nb ib)
open FractionFree (Size Read detBits)

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
    {n b k : X → ℕ} {A : (x : X) → Rows (n x)}
    {i j l : (x : X) → J (n x)} {u : (x : X) → Fin (n x)}

theorem correction_cost (hn : N E n) (hb : N E b) (ha : Read E A)
    (hs : ∀ x, Box (A x) (2^b x)) (hz : ∀ x, (A x).det ≠ 0)
    (hu : N E (fun x => (u x).val)) (hj : N E (fun x => (j x).val)) :
    I E (fun x => (coeffs (A x) (seg (n x) ((u x).val+1)) (A x (u x).succ) ᵥ* A x) (j x)) := by
  simp only [vecMul,dotProduct]
  apply I.sum (hn.add (.const 1))
  intro Y σ D e i hi
  have ht := (hu.comp e).add (.const 1)
  exact (coeff_cost (A := fun y => A (σ y)) (l := fun y => (u (σ y)).succ) (i := i)
    (hn.comp e) (hb.comp e) (ha.comp e) (fun _ => hs _) (fun _ => hz _) ht ht hi).mul
    (ha e i _ hi (hj.comp e))

theorem rounded_cost (hn : N E n) (hb : N E b) (ha : Read E A)
    (hs : ∀ x, Box (A x) (2^b x)) (hz : ∀ x, (A x).det ≠ 0)
    (hu : N E (fun x => (u x).val)) :
    Read E (fun x => rounded (A x) (u x)) := by
  intro Y σ D e i j hi hj
  have ht : N D (fun y => ((u (σ y)).succ).val) := (hu.comp e).add (.const 1)
  have he := correction_cost (A := fun y => A (σ y)) (u := fun y => u (σ y)) (j := j)
    (hn.comp e) (hb.comp e) (ha.comp e) (fun _ => hs _) (fun _ => hz _) (hu.comp e) hj
  apply (I.branch (FractionFree.fin_eq hi ht) ((ha e _ _ ht hj).sub he)
    (ha e _ _ hi hj)).congr
  intro y
  by_cases h : i y = (u (σ y)).succ
  · rw [if_pos h,h]
    simp only [Lattice.rounded,slide_at,Pi.sub_apply]
  · rw [if_neg h]
    simp only [Lattice.rounded,slide_away _ h]

theorem swap_cost (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val))
    (hl : N E (fun x => (l x).val)) :
    N E (fun x => (Equiv.swap (i x) (j x) (l x)).val) := by
  apply (N.branch (FractionFree.fin_eq hl hi) hj
    (N.branch (FractionFree.fin_eq hl hj) hi hl)).congr
  intro x
  simp only [Equiv.swap_apply_def]
  split_ifs <;> rfl

theorem trial_cost (hn : N E n) (hb : N E b) (ha : Read E A)
    (hs : ∀ x, Box (A x) (2^b x)) (hz : ∀ x, (A x).det ≠ 0)
    (hu : N E (fun x => (u x).val)) :
    Read E (fun x => trial (A x) (u x)) := by
  intro Y σ D e i j hi hj
  have hc := hu.comp e
  exact rounded_cost hn hb ha hs hz hu e _ _
    (swap_cost (i := fun y => (u (σ y)).castSucc) (j := fun y => (u (σ y)).succ)
      (l := i) hc (hc.add (.const 1)) hi) hj

theorem bad_cost (hn : N E n) (hb : N E b) (ha : Read E A)
    (hs : ∀ x, Box (A x) (2^b x)) (hz : ∀ x, (A x).det ≠ 0)
    (hu : N E (fun x => (u x).val)) :
    B E (fun x => Bad (A x) (u x)) := by
  have hk := hu.add (.const 1)
  have he : ∀ x, Box (trial (A x) (u x)) (2^(1+(n x+1)+b x)) := by
    intro x i j
    rw [pow_add,pow_add,pow_one]
    exact (trial_size (hz x) (hs x) (u x) i j).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
  have ht := vol_cost (A := fun x => trial (A x) (u x)) hn
    (((N.const 1).add (hn.add (.const 1))).add hb) (trial_cost hn hb ha hs hz hu) he hk
  exact ((I.const 4).mul ht).lt ((I.const 3).mul (vol_cost hn hb ha hs hk))

end RCost.Lattice

end

/-
Scanning the adjacent tests and executing a prescribed number of
updates. Both the loop bound and all temporary signed search bounds
are computable from the two polynomial counters.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress UCost
open Cost (Val nb ib)
open FractionFree (Size Read detBits)

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
    {n b k : X → ℕ} {A : (x : X) → Rows (n x)}
    {i j l : (x : X) → J (n x)} {u : (x : X) → Fin (n x)}

theorem move_cost (hn : N E n) (hb : N E b) (ha : Read E A)
    (hs : ∀ x, Box (A x) (2^b x)) (hz : ∀ x, (A x).det ≠ 0) :
    Read E (fun x => move (A x)) := by
  have hf : N E (fun x => first (n x) (Bad (A x))) := by
    apply N.first hn
    intro Y σ D e i hi
    exact bad_cost (A := fun y => A (σ y)) (u := i) (hn.comp e) (hb.comp e)
      (ha.comp e) (fun _ => hs _) (fun _ => hz _) hi
  intro Y σ D e i j hi hj
  apply I.split ((hf.lt hn).comp e)
  · intro Z τ U g h
    let a := e.trans g
    let u (z : Z) : Fin (n (σ (τ z))) := ⟨_,h z⟩
    have hu : Read U (fun z => trial (A (σ (τ z))) (u z)) :=
      trial_cost (A := fun z => A (σ (τ z))) (u := u) (hn.comp a) (hb.comp a)
        (ha.comp a) (fun _ => hs _) (fun _ => hz _) (hf.comp a)
    apply (hu (From.refl U) (fun z => i (τ z)) (fun z => j (τ z))
      (hi.comp g) (hj.comp g)).congr
    intro z
    exact congrArg (fun B : Rows (n (σ (τ z))) => B (i (τ z)) (j (τ z)))
      (show move (A (σ (τ z))) = trial (A (σ (τ z))) (u z) from dif_pos (h z)).symm
  · intro Z τ U g h
    apply ((ha e i j hi hj).comp g).congr
    intro z
    exact congrArg (fun B : Rows (n (σ (τ z))) => B (i (τ z)) (j (τ z)))
      (show move (A (σ (τ z))) = A (σ (τ z)) from dif_neg (h z)).symm

theorem steps_cost (hn : N E n) (hb : N E b) :
    N E (fun x => steps (n x) (b x)) := by
  have hm := hn.add (.const 1)
  exact (N.const 3).mul (((((hm.add (hb.mul (.const 2))).mul hm).mul hm)).add (.const 1))

theorem entryBits_cost (hn : N E n) (hb : N E b) (hk : N E k) :
    N E (fun x => entryBits (n x) (b x) (k x)) :=
  (((N.const 1).add (hn.add (.const 1))).mul hk).add hb

theorem frame_cost (hn : N E n) (hb : N E b) (ha : Read E A)
    (hs : ∀ x, Box (A x) (2^b x)) (hz : ∀ x, (A x).det ≠ 0) (hk : N E k) :
    Read E (fun x => frame (A x) (k x)) := by
  apply FractionFree.read_code
  apply P.loop hk (a := fun x j => FractionFree.code (S.K (χ x)) (frame (A x) j))
  · exact ha.pack (hn.add (.const 1))
  · intro Y σ D e j hj _ hv
    have hv' : Read D (fun y => frame (A (σ y)) (j y)) := FractionFree.read_code hv
    have hq : Read D (fun y => move (frame (A (σ y)) (j y))) :=
      move_cost (A := fun y => frame (A (σ y)) (j y)) (hn.comp e)
        (entryBits_cost (hn.comp e) (hb.comp e) hj) hv'
        (fun y => frame_height (hz _) (hs _) _) (fun y => frame_ne (hz _) _)
    exact hq.pack ((hn.comp e).add (.const 1))
  · refine ⟨_,(hn.add (.const 1)).small.nb.bits.max
      ((entryBits_cost hn hb hk).small.bits.add (.const 2)),?_⟩
    intro x j hj
    refine FractionFree.code_height _ (A := frame (A x) j) (b := entryBits (n x) (b x) (k x)) ?_
    intro i l
    exact (frame_height (hz x) (hs x) j i l).trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hj) _))

end RCost.Lattice

end

/-
An unconditional signed-comparison implementation of the bounded
simultaneous approximation primitive. All auxiliary bit lengths
come from the dimension counters n and m.
-/

noncomputable section
namespace RCost.Lattice
open Matrix WScaling WScaling.Compress UCost
open Cost (Val nb ib)
open FractionFree (Size Read detBits)

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
    {n b k : X → ℕ} {A : (x : X) → Rows (n x)}
    {i j l : (x : X) → J (n x)} {u : (x : X) → Fin (n x)}

theorem start_cost {T : X → ℕ} {a : (x : X) → Weight (n x)}
    (hT : I E (fun x => (T x : ℤ))) (ha : UCost.RCost.Access E a) :
    Read E (fun x => start (a x) (T x)) := by
  intro Y σ D e i j hi hj
  have hz : N D (fun y => (0 : J (n (σ y))).val) := N.const 0
  simp only [start,of_apply]
  apply I.ite (FractionFree.fin_eq hi hz)
  · intro Z τ U g _
    apply I.split ((FractionFree.fin_eq hj hz).comp g)
    · intro W ρ V d h
      exact (I.const 1).congr fun w => by rw [h w,Fin.cons_zero]
    · intro W ρ V d h
      have hn (w : W) : (j (τ (ρ w))).val ≠ 0 :=
        fun he => h w (Fin.ext he)
      let l (w : W) : Fin (n (σ (τ (ρ w)))) :=
        ⟨(j (τ (ρ w))).val-1,by
          have hl : (j (τ (ρ w))).val < n (σ (τ (ρ w)))+1 := (j (τ (ρ w))).isLt
          have := hn w
          omega⟩
      have he (w : W) : j (τ (ρ w)) = (l w).succ :=
        Fin.ext (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hn w))).symm
      exact (ha ((e.trans g).trans d) l (((hj.comp g).comp d).sub (.const 1))).congr
        fun w => by rw [he w,Fin.cons_succ]
  · intro Z τ U g _
    exact I.branch ((FractionFree.fin_eq hi hj).comp g) ((hT.comp e).comp g) (.const 0)

theorem output_cost (hn : N E n) (hb : N E b) (ha : Read E A)
    (hs : ∀ x, Box (A x) (2^b x)) (hz : ∀ x, (A x).det ≠ 0) :
    I E (fun x => frame (A x) (steps (n x) (b x)) 0 0) :=
  frame_cost hn hb ha hs hz (steps_cost hn hb) (From.refl E)
    (fun _ => 0) (fun _ => 0) (.const 0) (.const 0)

end RCost.Lattice

namespace RCost.Strong
open Matrix WScaling WScaling.Compress UCost Lattice
open Cost (Val nb ib)

theorem shortMachine (S : Spec) : ShortMachine S := by
  intro X χ E n m hn hm a ha h
  let T x := limit (n x) (m x)
  let b x := span (n x) (m x)
  let A x := start (a x) (T x)
  let k x := steps (n x) (b x)
  have hz (x : X) : (A x).det ≠ 0 := start_ne _ (limit_pos ..)
  have hs (x : X) : Box (A x) (2^b x) :=
    fun i j => (start_box (h x) (limit_pos ..) i j).trans (limit_lt ..).le
  have hp : I E (fun x => frame (A x) (k x) 0 0) :=
    Lattice.output_cost (A := A) hn (span_cost hn hm)
      (start_cost (T := T) (a := a) (limit_cost hn hm) ha) hs hz
  have he (x : X) : ∃ u : Row (a x) (T x),
      u.q = frame (A x) (k x) 0 0 ∧ u.Short (radius (m x)) := by
    apply short_lead (K := radius (m x)) (frame_ne (hz x) _) (frame_stable (hz x) (hs x))
      ((within_start (a x) (T x)).frame _)
    rw [frame_last]
    exact start_last _ _
  choose u hu hw using he
  exact ⟨u,hp.congr (fun x => (hu x).symm),hw⟩

end RCost.Strong

end

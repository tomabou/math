import GMP.Capped.Adapter
import GMP.Near.Scale.Compute

/-!
# The first width that admits a packed near table

At quota one the threshold is 3^10000. Two consecutive vertex
counts can have this same quota and the same odd short length,
yet require opposite choices. We derive the exact costs from the
charged doubling loop, three power tests and the final comparison.
The witness uses symbolic powers throughout.
-/

namespace GMP.NearSwitch

/-- Physical multiplicities for the two orientations at four axes. -/
theorem multiplicities :
    Near.Visit.choices 9 = 1035496 ∧
      Near.Partition.smallFactor true 4 = 360 ∧
      Near.Partition.smallFactor false 4 = 3075423210 :=
  ⟨rfl,rfl,rfl⟩

private theorem doubling (top fuel i r : ℕ) (hr : r ≤ Nat.clog 2 top)
    (steps : Nat.clog 2 top < r+fuel) :
    (Cost.untilFrom (Outer.doubleStep top) fuel i (2^r,r)).2 =
      4+9*(Nat.clog 2 top - r) := by
  induction fuel generalizing i r with
  | zero => omega
  | succ fuel ih =>
    rw [Cost.untilFrom]
    rcases hr.eq_or_lt with eq|lt
    · rw [Outer.double_enough _ _ _ _ ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp eq.ge)]
      simp [eq]
    rw [Outer.double_again _ _ _ _ (Nat.pow_lt_of_lt_clog lt),← pow_succ']
    have time := ih (i+1) (r+1) lt (by omega)
    simp only [Bool.false_eq_true,ite_false]
    omega

/-- Positive vertex counts leave fuel for the successful exit test. -/
theorem bits {n : ℕ} (hn : 0 < n) :
    Outer.bits n = (Time.width n,7+9*Time.width n) := by
  have enough : Nat.clog 2 (2*n) < 0+2*n :=
    (Outer.width_le n).trans_lt (by omega)
  have t := doubling (2*n) (2*n) 0 0 (Nat.zero_le _) enough
  rw [pow_zero] at t
  apply Prod.ext (Outer.bits_spec n).1
  simp only [Outer.bits,Cost.bind,Cost.mul,Cost.repeatUntil,Cost.ret,Time.width]
  omega

/-- The second logarithm enters additively when setting the jump base.
All counters and powers are computed by the charged routine. -/
theorem parameters {n : ℕ} (hn : 0 < n) (B : ℕ) :
    let w := Time.width n
    let s := Time.width w
    Near.Scale.compute (n,B) =
      ((Near.Scale.jump n,Near.Scale.period n B,B^20,Near.Scale.chip n),
        78+9*w+9*s+3*(s/32)) := by
  have w := Time.width_pos hn
  have d : Outer.ticks 4 = 8 := by norm_num [Outer.ticks]
  have b : Outer.ticks 120 = 22 := by norm_num [Outer.ticks]
  have p : Outer.ticks 20 = 14 := by norm_num [Outer.ticks]
  apply Prod.ext (Near.Scale.compute_spec n B).1
  simp only [Near.Scale.compute,Cost.bind,bits hn,bits w,Cost.mul,Cost.add,Cost.div,
    Near.Scale.doubling_eq,Outer.power_eq,Cost.ret,d,b,p]
  omega

set_option exponentiation.threshold 10000

private theorem fails {n ℓ : ℕ} (hi : n < 2*ℓ^2) (hl : 0 < ℓ)
    (big : 2^999 ≤ ℓ^2) {a b : ℕ} (pos : 0 < a) (ha : a ≤ 999) (hb : 2+2*a ≤ b) :
    ¬ ℓ^b ≤ n^a := by
  apply not_le_of_gt
  calc
    n^a < (2*ℓ^2)^a := Nat.pow_lt_pow_left hi pos.ne'
    _ = 2^a*ℓ^(2*a) := by rw [mul_pow,pow_mul]
    _ ≤ ℓ^2*ℓ^(2*a) := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha).trans big)
    _ ≤ ℓ^b := by rw [← pow_add]; exact Nat.pow_le_pow_right hl hb

private theorem thresholds {n ℓ : ℕ} (hi : n < 2*ℓ^2) (hl : 0 < ℓ)
    (big : 2^999 ≤ ℓ^2) :
    Outer.within 1 8 n ℓ = (false,17) ∧
      Outer.within 3 13 n ℓ = (false,25) ∧
      Outer.within 999 2000 n ℓ = (false,73) := by
  have a := fails hi hl big (a := 1) (b := 8) (by decide) (by decide) (by decide)
  have b := fails hi hl big (a := 3) (b := 13) (by decide) (by decide) (by decide)
  have c := fails hi hl big (a := 999) (b := 2000) (by decide) (by decide) (by decide)
  simp only [Outer.within_eq,a,b,c,decide_false]
  norm_num [Outer.ticks]

def threshold : ℕ := 3^10000

/-- At quota one, the near decision costs 176 plus nine per doubling. -/
theorem issued {n ℓ : ℕ} (lo : ℓ^2 ≤ n) (hi : n < 2*ℓ^2) (big : 2^999 ≤ ℓ^2) :
    Outer.configure n ℓ = ((ℓ,1,3,decide (threshold ≤ Time.width n)),176+9*Time.width n) := by
  have hp : 0 < ℓ^2 := (pow_pos (by decide : 0 < (2 : ℕ)) 999).trans_le big
  have hn := hp.trans_le lo
  have hl : 0 < ℓ := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  obtain ⟨a,b,c⟩ := thresholds hi hl big
  have quota : n / ℓ^2 = 1 := Nat.div_eq_of_lt_le (by rw [one_mul]; exact lo) hi
  have ticks : Outer.ticks 10000 = 38 := by norm_num [Outer.ticks]
  simp only [Outer.configure,Cost.branch,a,b,c,Bool.false_eq_true,ite_false,
    Outer.near,Cost.bind,Cost.mul,Cost.div,Cost.add,Cost.le,Cost.ret,bits hn,
    Outer.positive_eq,Outer.power_eq,← pow_two,quota,ticks]
  exact Prod.ext rfl (by dsimp only; omega)

private theorem odd_index {t : ℕ} (odd : Odd t) (big : 1003 ≤ t) :
    ∃ q : ℕ, 500 ≤ q ∧ 2*q+3 = t := by
  obtain ⟨x,eq⟩ := odd
  exact ⟨x-1,by omega,by omega⟩

private theorem index : ∃ q : ℕ, 500 ≤ q ∧ 2*q+3 = threshold :=
  odd_index (Odd.pow (show Odd (3:ℕ) from ⟨1,rfl⟩))
    ((by decide : 1003 ≤ (3 : ℕ)^7).trans
      (Nat.pow_le_pow_right (by decide) (show 7 ≤ 10000 by decide)))

private theorem widths (q : ℕ) :
    let n := 2*(2^q)^2
    Time.width n = 2*q+2 ∧ Time.width (n+1) = 2*q+3 := by
  let n := 2*(2^q)^2
  have e : 2*n = 2^(2*q+2) := by
    dsimp [n]
    rw [pow_add, Nat.mul_comm 2 q,pow_mul]
    ring
  change Nat.clog 2 (2*n) = _ ∧ Nat.clog 2 (2*(n+1)) = _
  constructor
  · rw [e,Nat.clog_pow _ _ (by decide)]
  apply Nat.le_antisymm
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have hn : 0 < n := by unfold n; positivity
    rw [show 2*q+3 = 2*q+2+1 by omega,pow_succ,← e]
    omega
  · exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by rw [← e]; omega)

/-- Both choices have the same quota and incur a two-step adapter check. -/
theorem adapter (ℓ : ℕ) (packed : Bool) (s : Outer.Board) :
    Capped.choose ((ℓ,1,3,packed),s) = (1,2) := rfl

/-- Consecutive sizes, one common short layer and opposite near flags.
Writing x = 2^q, choose length x+1 and sizes 2x², 2x²+1. -/
theorem adjacent_at :
    ∃ n k : ℕ, 4 ≤ k ∧ n = 2*(2*k)^2 ∧ k ≤ Driver.layerCount n ∧ k ≤ Driver.layerCount (n+1) ∧
      Time.width n + 1 = threshold ∧ Time.width (n+1) = threshold ∧
      Outer.configure n (Driver.dist k) =
        ((Driver.dist k,1,3,false),176+9*Time.width n) ∧
      Outer.configure (n+1) (Driver.dist k) =
        ((Driver.dist k,1,3,true),176+9*Time.width (n+1)) := by
  obtain ⟨q,hq,et⟩ := index
  let x : ℕ := 2^q
  let n := 2*x^2
  let k : ℕ := 2^(q-1)
  have len : Driver.dist k = x+1 := by
    dsimp [Driver.dist,x,k]
    rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ q by omega)]
  have bound : 4 ≤ x :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ q by omega)
  have big : 2^999 ≤ (x+1)^2 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.le_succ x) 2)
    unfold x
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have lo : (x+1)^2 ≤ n := by unfold n; nlinarith [Nat.mul_le_mul_right x bound]
  have hi : n+1 < 2*(x+1)^2 := by unfold n; nlinarith
  have fits (z : ℕ) (h : n ≤ z) : k ≤ Driver.layerCount z := by
    have room := Nat.le_sqrt.mpr (show (x+1)*(x+1) ≤ z by rw [← pow_two]; exact lo.trans h)
    unfold Driver.dist at len
    unfold Driver.layerCount
    omega
  obtain ⟨w,v⟩ := widths q
  change Time.width n = 2*q+2 at w
  change Time.width (n+1) = 2*q+3 at v
  have enough : 4 ≤ k :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ q-1 by omega)
  have identity : 2*k = x := by unfold Driver.dist at len; omega
  refine ⟨n,k,enough,by rw [identity],fits n le_rfl,fits _ (Nat.le_succ _),by omega,
    v.trans et,?_⟩
  have neg : ¬ threshold ≤ Time.width n := by omega
  have pos : threshold ≤ Time.width (n+1) := (v.trans et).ge
  rw [len,issued lo (Nat.lt_of_succ_lt hi) big, issued (lo.trans (Nat.le_succ _)) hi big,
    decide_eq_false neg,decide_eq_true pos]
  exact ⟨rfl,rfl⟩

theorem adjacent :
    ∃ n k : ℕ, 0 < k ∧ k ≤ Driver.layerCount n ∧ k ≤ Driver.layerCount (n+1) ∧
      Time.width n + 1 = threshold ∧ Time.width (n+1) = threshold ∧
      Outer.configure n (Driver.dist k) =
        ((Driver.dist k,1,3,false),176+9*Time.width n) ∧
      Outer.configure (n+1) (Driver.dist k) =
        ((Driver.dist k,1,3,true),176+9*Time.width (n+1)) := by
  obtain ⟨n,k,h,_,v⟩ := adjacent_at
  exact ⟨n,k,by omega,v⟩

end GMP.NearSwitch

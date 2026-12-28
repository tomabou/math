import GMP.Near.Geo.Locate

/-!
# Numerical range of geometric address prefixes

No sortedness or correctness of the point data is assumed here. Every
accepted candidate was first checked against the size of its block.
This bounds the resulting digits, place values, products and sums in
the two product encoders. Hypothetical malformed raw inputs and their
own addresses have no such size guarantee.
-/

namespace GMP.Near.CoordinateChecks

open GMP.Cost GMP.Queries.Digit GMP.Near.Micro GMP.Near.Fixed Geo

/-- A successful step is bounded by the acceptance test. An unsuccessful
step preserves the previous candidate in units of the old place value. -/
theorem ceiling (f : ℕ → Bool) (d n : ℕ) (ok : ∀ j, f j = true → j ≤ n) :
    Geo.lift d f ≤ n := by
  have a : ∀ i ≤ d,
      sweep (fun k a => Geo.advance f a (2^(d-k-1))) 0 i * 2^(d-i) ≤ n := by
    intro i hi
    induction i with
    | zero => rw [sweep,zero_mul]; exact Nat.zero_le _
    | succ i ih =>
      let x := sweep (fun k a => Geo.advance f a (2^(d-k-1))) 0 i
      let p := 2^(d-i-1)
      change (2*x + (f ((2*x+1)*p)).toNat)*p ≤ n
      cases e : f ((2*x+1)*p) with
      | true => exact ok _ e
      | false =>
        have b := ih (by omega)
        rw [show d-i = d-i-1+1 by omega,pow_succ',← mul_assoc,mul_comm _ 2] at b
        exact b
  simpa only [Geo.lift,Nat.sub_self,pow_zero,mul_one] using a d le_rfl

theorem bounded (x : Geo.Search) : lower x ≤ 2^x.1.1.1.h := by
  apply le_trans (b := 2^depth x)
  · apply ceiling
    intro j ok
    by_contra! too_big
    simp [Geo.test,too_big,(Nat.ne_of_gt ((Nat.zero_le _).trans_lt too_big))] at ok
  · apply Nat.pow_le_pow_right (by decide)
    unfold depth
    split <;> omega

theorem computed (x : Geo.Search) :
    (lowerCode.run x).1 ≤ 2^x.1.1.1.h := by
  rw [lowerCode.value]
  exact bounded x

theorem point_digit (z : Product.Job ℕ) (i : ℕ) :
    Product.pdigit z i < Geo.base z.1.1.1.h := by
  have b : Product.rank Product.pkey z i ≤ 2^z.1.1.1.h :=
    bounded (z.1,z.2.1,i,Product.pkey z i)
  unfold Product.pdigit point high Geo.base
  exact (Nat.div_le_self _ _).trans_lt (by omega)

theorem query_digit (z : Product.Job (Array ℕ)) (i : ℕ) :
    Product.qdigit z i < Geo.base z.1.1.1.h :=
  sibling_lt (bounded (z.1,z.2.1,i,Product.qkey z i)) _

variable {X : Type} {w p n : X → ℕ} {f : X → ℕ → ℕ}

/-- The integer update used by the original encoding loop. -/
def update (rad : Code w p)
    (digit : Code (extended w) (fun z : X × ℕ × ℕ => f z.1 z.2.1)) :
    Code (extended w) (fun z : X × ℕ × ℕ => z.2.2 + p z.1 ^ z.2.1 * f z.1 z.2.1) := by
  let current : Code (extended w) (fun z : X × ℕ × ℕ => z.2.2) := Code.fixed _ (by fixed_formula)
  let i : Code (extended w) (fun z : X × ℕ × ℕ => z.2.1) := Code.fixed _ (by fixed_formula)
  let r := (rad.left (ℕ × ℕ)).weaken (v := extended w) (fun _ => Nat.le_add_right _ _)
  exact current.add ((r.pow i (Poly.index w)).mul digit)

def Fits (program : X → Run ℕ) (rad len : X → ℕ) : Prop :=
  ∃ count init step, ∃ digit : X → ℕ → ℕ, program = execute count init step ∧ ∀ x,
    (count x).1 = len x ∧ (init x).1 = 0 ∧ (program x).1 < rad x ^ len x ∧
    (∀ i v, digit x i < rad x ∧ (step (x,i,v)).1 = v + rad x ^ i * digit x i) ∧
      ∀ i ≤ len x, (loop i (body step x) (init x).1).1 < rad x ^ i ∧
        ∀ j < i, rad x ^ j * digit x j < rad x ^ i ∧
          ∀ t ≤ j, rad x ^ t ≤ rad x ^ i

theorem prefixes (rad : Code w p) (count : Code w n) (small : Poly w n)
    (digit : Code (extended w) (fun z : X × ℕ × ℕ => f z.1 z.2.1))
    (pos : ∀ x, 0 < p x) (fit : ∀ x i, f x i < p x) :
    Fits (encodeCode (f := f) rad count small digit).run p n := by
  refine ⟨count.run,(Code.number w 0).run,(update (f := f) rad digit).run,f,rfl,?_⟩
  intro x
  refine ⟨count.value x,(Code.number w 0).value x,?_,?_,?_⟩
  · rw [Code.value]
    exact encode_lt (pos x) (fun j _ => fit x j)
  · exact fun i v => ⟨fit x i,(update (f := f) rad digit).value (x,i,v)⟩
  intro i _
  constructor
  · rw [(Code.number w 0).value,loop_result _ _ _ _ (update (f := f) rad digit).value]
    exact encode_lt (v := f x) (n := i) (pos x) (fun j _ => fit x j)
  intro j hj
  refine ⟨?_,fun t ht => Nat.pow_le_pow_right (pos x) (ht.trans hj.le)⟩
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (pos x) hj)
  rw [pow_succ]
  exact Nat.mul_lt_mul_of_pos_left (fit x j) (pow_pos (pos x) j)

theorem address : Fits Product.addressCode.run (fun z => Geo.base z.1.1.1.h)
    (fun z => z.1.1.1.k) :=
  prefixes (f := Product.pdigit) Product.baseCode Product.count Product.count_small
    Product.pDigitCode (fun _ => Nat.succ_pos _) point_digit

theorem goal : Fits Product.goalCode.run (fun z => Geo.base z.1.1.1.h)
    (fun z => z.1.1.1.k) :=
  prefixes (f := Product.qdigit) Product.baseCode Product.count Product.count_small
    Product.qDigitCode (fun _ => Nat.succ_pos _) query_digit

end GMP.Near.CoordinateChecks

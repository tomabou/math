import GMP.Epoch.Twin
import GMP.Near.Replay.Menu

/-!
# All thirteen-digit numerical copies, including unused slots

A copy number selects a test. The two six-digit words inside the
number address a separate square matrix. We check the whole range,
including ineligible combinations of digits that no caller issues.
-/

namespace GMP.Near.Replay.Address13

open GMP.Queries.Digit

/-- A new digit and its suffix, including the product before addition. -/
def Step (r k d q : ℕ) :=
  d < r ∧ q < k ∧ r*q ≤ digit r d q ∧ digit r d q < r*k

private theorem peel {r k i : ℕ} (hr : 0 < r) (h : i < r*k) :
    Step r k (i%r) (i/r) := by
  have a := Nat.mod_lt i hr
  have b := (Nat.div_lt_iff_lt_mul hr).2 (h.trans_eq (Nat.mul_comm ..))
  exact ⟨a,b,Nat.le_add_left ..,digit_lt a b⟩

/-- The five multiply-adds of `pack`, starting with the most significant pair. -/
def Word (r : ℕ) (u : Letters) :=
  let a := digit r u.2.1 u.2.2
  let b := digit r u.1.2.2.2 a
  let c := digit r u.1.2.2.1 b
  let d := digit r u.1.2.1 c
  Step r r u.2.1 u.2.2 ∧ Step r (r*r) u.1.2.2.2 a ∧
    Step r (r*(r*r)) u.1.2.2.1 b ∧ Step r (r*(r*(r*r))) u.1.2.1 c ∧
    Step r (r*(r*(r*(r*r)))) u.1.1 d

private theorem word {r i : ℕ} (hr : 0 < r) (h : i < six r) :
    Word r (unpack r i) := by
  unfold six at h
  have a := peel hr h
  have b := peel hr a.2.1
  have c := peel hr b.2.1
  have d := peel hr c.2.1
  simp only [Word,unpack,digit,Nat.mod_add_div]
  exact ⟨peel hr d.2.1,d,c,b,a⟩

theorem Word.small {r : ℕ} {u : Letters} (h : Word r u) :
    ∀ i ∈ indices u, i < r := by
  obtain ⟨a,b,c,d,e⟩ := h
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false]
  intro i hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  exacts [e.1,d.1,c.1,b.1,a.1,a.2.1]

def Stages (r : ℕ) (z : Indexed) :=
  let a := pack r z.1.1
  let b := pack r z.1.2.1
  let c := digit (six r) a b
  Word r z.1.1 ∧ Word r z.1.2.1 ∧ Step (six r) (six r) a b ∧
    Step r (six r*six r) z.1.2.2 c ∧
    Step 2 (r*(six r*six r)) z.2.toNat (digit r z.1.2.2 c)

/-- The converse to `Fits.read` on all copy numbers. The decoded digits
need only be in range. Some are below the eligibility threshold `2*t`. -/
theorem slot {t i : ℕ} (h : i < copies t) :
    Stages (span t) (decode (span t) i) ∧ number (span t) (decode (span t) i) = i := by
  let r := span t
  have hr : 0 < r := Nat.succ_pos _
  have hs : 0 < six r := Nat.mul_pos hr (Nat.mul_pos hr (Nat.mul_pos hr
    (Nat.mul_pos hr (Nat.mul_pos hr hr))))
  change i < 2*(r*(six r*six r)) at h
  have a := peel (by decide : 0 < 2) h
  have b := peel hr a.2.1
  have c := peel hs b.2.1
  have bit : (decide (i%2 = 1)).toNat = i%2 := by
    rcases Nat.mod_two_eq_zero_or_one i with e|e <;> rw [e] <;> rfl
  have back (x : ℕ) : pack r (unpack r x) = x := by
    simp only [pack,unpack,digit,Nat.mod_add_div]
  change Stages r (decode r i) ∧ number r (decode r i) = i
  simp only [Stages,number,decode,back,bit,digit,Nat.mod_add_div]
  exact ⟨⟨word hr c.1,word hr c.2.1,c,b,a⟩,trivial⟩

section Charges

open GMP.Cost GMP.Near.Fixed

variable {X Y Z : Type} {a : X → Y} {b : X → Z}
  {i j : X → ℕ} (x : X)

-- Price each constructor before simplifying the numerical sums.
private theorem pure_cost (s : Scalar Bit Y) (p : View Bit a) :
    ((Formula.pure s p).run x).2 = 0 := rfl

private theorem pair_cost (p : Formula Bit a) (q : Formula Bit b) :
    ((p.pair q).run x).2 = (p.run x).2 + (q.run x).2 + 2 := rfl

private theorem add_cost (p : Formula Bit i) (q : Formula Bit j) :
    ((p.add q).run x).2 = (p.run x).2 + (q.run x).2 + 4 := rfl

private theorem mul_cost (p : Formula Bit i) (q : Formula Bit j) :
    ((p.mul q).run x).2 = (p.run x).2 + (q.run x).2 + 4 := rfl

private theorem nat_cost {f : X → Bool} (p : Formula Bit f) :
    (p.toNat.run x).2 = (p.run x).2 + 1 := by
  simp only [Formula.toNat,Cost.branch,Cost.ret]
  split <;> rfl

end Charges

/-- The actual epoch header and its fixed-record charge.
The copy count is a length. It can equal the stated capacity. -/
theorem budget {t B : ℕ} (h : t+1 ≤ B) :
    Epoch.sizeCode.run t = ((96*t,2*(span t)^13),162) ∧
    (∀ j ≤ 13, (span t)^j ≤ copies t) ∧
    copies t ≤ 2*(28*B)^13 ∧ 2*(28*B)^13 ≤ 2*28^13*B^17 := by
  have fee : (Epoch.sizeCode.run t).2 = 162 := by rfl
  refine ⟨Prod.ext ?_ fee,?_,?_,?_⟩
  · rw [Epoch.sizeCode.value,Epoch.sizeOfDay,copies_eq]
  · intro j hj
    rw [copies_eq,two_mul]
    exact (Nat.pow_le_pow_right (by unfold span; omega) hj).trans (Nat.le_add_right ..)
  · rw [copies_eq]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by unfold span; omega) 13)
  rw [mul_pow,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 13 ≤ 17))

/-- `Ready.stored` gives values with default-zero reads. Recover the actual
allocation length from initialization and the last update, if any. -/
theorem square_size (d : Sheet) :
    (prepare d).1.2.2.2.size = span d.1 * span d.1 := by
  let v := (d,(order d).1)
  let r := span d.1
  have all (k : ℕ) : (Cost.loop k (cycle r) (initial v).1).1.size = r*r := by
    cases k with
    | zero =>
      obtain ⟨_,init⟩ := Fixed.table_spec lengthCode fillCode 0
      exact (init v).1.size
    | succ k =>
      rw [Cost.loop_succ]
      obtain ⟨_,last⟩ := Fixed.table_spec squareCode changeCode 0
      exact (last ((r,(Cost.loop k (cycle r) (initial v).1).1),k)).1.size
  simp only [prepare,Reduction.ArrayCode.keep,setup,Fixed.stage,Cost.bind,
    update,headerCode.value,header,roll]
  exact all d.1

attribute [local irreducible] prepare encode

/-- For each of the two six-by-six evaluations in `combine`, all
row-major addresses and the products forming them are in bounds. -/
theorem reads (d : Sheet) {i : ℕ} (hi : i < copies d.1) (y : Radix.Key) :
    let p := (prepare d).1
    let r := span d.1
    let z := (decode r i).1
    ∀ a ∈ indices z.1 ++ indices z.2.1, ∀ b ∈ indices (lower p y),
      a*r ≤ a*r+b ∧ a*r+b < p.2.2.2.size := by
  obtain ⟨_,init⟩ := prepare_spec
  have row := (lower_spec (init d).2.1 y).inside ⟨Nat.zero_le _,Nat.zero_le _⟩
  rw [(init d).1] at row
  obtain ⟨u,v,_⟩ := (slot hi).1
  intro p r z a ha b hb
  have h : a < r := (List.mem_append.mp ha).elim (u.small a) (v.small a)
  refine ⟨Nat.le_add_right ..,?_⟩
  unfold p
  rw [square_size]
  exact address h (row _ hb).2

/-- Both bit choices share the rank translations. The fixed-record
charge includes the arithmetic in both branches and four assignments. -/
theorem issue_cost (p : Deck) (q : Question) :
    let v := issue (p,q)
    Aggregate.copy v.1 true = Aggregate.copy v.1 false + 1 ∧
    v.2 = (encode (p,q.1.1)).2 + (encode (p,q.1.2)).2 + 530 := by
  have fee (x : Trial × Letters × Letters) : (formCode.run x).2 = 526 := by
    simp only [formCode,pure_cost,pair_cost,add_cost,mul_cost,nat_cost,Nat.reduceAdd]
  simp only [issue,ticket,codes,Fixed.both,Cost.bind,Cost.ret,formCode.value,fee,formulate,copy_eq]
  constructor
  · change 1 + _ = 0 + _ + 1
    rw [Nat.zero_add,Nat.add_comm 1]
  simp only [Nat.add_zero,Nat.add_assoc,Nat.reduceAdd]

/-- A disabled column cancels on every row. Its two padded terms and
four equal interval terms can have a positive six-digit code. -/
theorem disabled {p : Deck} (h : Ready p) :
    let u := (encode (p,blank)).1
    (∀ v, total ((span p.1.1,p.2.2.2),u,v) = 0) ∧
    (p.1.1 = 0 → pack (span p.1.1) u = 15) := by
  obtain ⟨_,read⟩ := encode_spec
  have ready := (read h blank.1 blank.2).1
  refine ⟨empty_total h ready,?_⟩
  intro ht
  obtain ⟨a,loc,e⟩ := ready
  have low {i : ℕ} (v : i ≤ width p.1) : i = 0 := by
    rw [width,ht] at v
    omega
  have ha : a = (0,0,0,0) :=
    Prod.ext (low loc.1.length) (Prod.ext (low loc.2.1.length)
      (Prod.ext (low loc.2.2.1.length) (low loc.2.2.2.length)))
  rw [e,ha,ht]
  rfl

end GMP.Near.Replay.Address13

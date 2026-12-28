import GMP.Near.Replay.Individual

/-!
# Naming a numerical test

Six ordinary array addresses specify one side. A pair of these
and one third-point address suffice for the entire test. These
are row-major indices of a table of polynomial size.
-/

namespace GMP.Near.Replay

open GMP.Queries.Digit GMP.Near.Fixed

def digit (n i j : ℕ) := i+n*j
def six (n : ℕ) := n*(n*(n*(n*(n*n))))

def pack (n : ℕ) (p : Letters) :=
  digit n p.1.1 (digit n p.1.2.1 (digit n p.1.2.2.1 (digit n p.1.2.2.2
    (digit n p.2.1 p.2.2))))

def unpack (n i : ℕ) : Letters :=
  let j := i/n
  let k := j/n
  let l := k/n
  let m := l/n
  ((i%n,j%n,k%n,l%n),m%n,m/n)

variable {n i j k t : ℕ} {p q : Letters}

theorem read_low (h : i < n) : digit n i j % n = i := by
  rw [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem read_high (h : i < n) : digit n i j / n = j := by
  rw [digit,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,zero_add]

theorem digit_lt (h : i < n) (v : j < k) : digit n i j < n*k := by
  have e := Nat.mul_le_mul_left n v
  rw [Nat.mul_succ] at e
  unfold digit
  omega

theorem Inside.small (s : Inside t p) :
    p.1.1 < span t ∧ p.1.2.1 < span t ∧ p.1.2.2.1 < span t ∧
    p.1.2.2.2 < span t ∧ p.2.1 < span t ∧ p.2.2 < span t :=
  ⟨(s _ (by simp [indices] : p.1.1 ∈ indices p)).2,
    (s _ (by simp [indices] : p.1.2.1 ∈ indices p)).2,
    (s _ (by simp [indices] : p.1.2.2.1 ∈ indices p)).2,
    (s _ (by simp [indices] : p.1.2.2.2 ∈ indices p)).2,
    (s _ (by simp [indices] : p.2.1 ∈ indices p)).2,
    (s _ (by simp [indices] : p.2.2 ∈ indices p)).2⟩

theorem Inside.pack_lt (s : Inside t p) : pack (span t) p < six (span t) := by
  obtain ⟨a,b,c,d,e,f⟩ := s.small
  exact digit_lt a (digit_lt b (digit_lt c (digit_lt d (digit_lt e f))))

theorem Inside.unpack (s : Inside t p) : Replay.unpack (span t) (pack (span t) p) = p := by
  obtain ⟨a,b,c,d,e,_⟩ := s.small
  simp only [pack,Replay.unpack,read_low a,read_low b,read_low c,read_low d,read_low e,
    read_high a,read_high b,read_high c,read_high d,read_high e]

abbrev Request := Letters × Letters × ℕ
abbrev Indexed := Request × Bool

def widthOf (n : ℕ) := 2*(n*(six n*six n))
def copies (t : ℕ) := widthOf (span t)

def number (n : ℕ) (v : Indexed) :=
  digit 2 v.2.toNat (digit n v.1.2.2 (digit (six n) (pack n v.1.1) (pack n v.1.2.1)))

def decode (n i : ℕ) : Indexed :=
  let j := i/2
  let k := j/n
  ((unpack n (k%six n),unpack n (k/six n),j%n),decide (i%2 = 1))

def Fits (t : ℕ) (q : Request) :=
  Inside t q.1 ∧ Inside t q.2.1 ∧ q.2.2 < span t

theorem bool_lt (b : Bool) : b.toNat < 2 := by cases b <;> decide

theorem Fits.bound {z : Request} (h : Fits t z) (b : Bool) :
    number (span t) (z,b) < copies t :=
  digit_lt (bool_lt _) (digit_lt h.2.2 (digit_lt h.1.pack_lt h.2.1.pack_lt))

theorem Fits.read {z : Request} (h : Fits t z) (b : Bool) :
    decode (span t) (number (span t) (z,b)) = (z,b) := by
  simp only [decode,number,read_high (bool_lt b),read_low (bool_lt b),
    read_high h.2.2,read_low h.2.2,read_high h.1.pack_lt,read_low h.1.pack_lt,
    h.1.unpack,h.2.1.unpack]
  cases b <;> rfl

def copiesCode : Formula Bit copies := by fixed_formula
def numberCode : Formula Bit (fun z : ℕ × Indexed => number z.1 z.2) := by fixed_formula
def decodeCode : Formula Bit (fun z : ℕ × ℕ => decode z.1 z.2) := by fixed_formula

theorem copies_eq (t : ℕ) : copies t = 2*(span t)^13 := by
  unfold copies widthOf six
  ring

theorem copies_le {b c : ℕ} (h : t ≤ c*b) (pos : 0 < b) :
    copies t ≤ (2*(28*c+2)^13)*b^17 := by
  have bound : span t ≤ (28*c+2)*b := by rw [Nat.add_mul,Nat.mul_assoc]; unfold span; omega
  have f := Nat.pow_le_pow_left bound 13
  rw [mul_pow] at f
  rw [copies_eq,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (f.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right pos (by decide : 13 ≤ 17))))

end GMP.Near.Replay

/-! # A single scalar program for actual and synthetic rows -/

namespace GMP.Near.Replay

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

def bonus (d : Sheet) (r : Radix.Key) (j : ℕ) :=
  if j = 0 then 0 else if j ≤ 2*d.1 then raw (extra d (j-1)) r else 0

def bonusAt (z : Sheet × Radix.Key × ℕ) :=
  if z.2.2 = 0 then 0 else if z.2.2 ≤ 2*z.1.1 then one (extra z.1 (z.2.2-1),z.2.1) else 0

def flag (b : Bool) : Bit := if b then 1 else 0
def zero (x : Bit) := decide (x = 0)
def positive (x : Bit) := !(zero x)

def zeroCode : Formula Bit zero := ⟨Cost.isZero,.isZero .arg,fun _ => rfl⟩
def positiveCode : Formula Bit positive := by fixed_formula [zeroCode]
def bonusCode : Formula Bit bonusAt := by fixed_formula [oneCode]

theorem bonus_eq (d : Sheet) (r : Radix.Key) (j : ℕ) :
    bonusAt (d,r,j) = bonus d r j := rfl

abbrev Visit := Deck × ℕ × Radix.Key

def value (p : Deck) (r : Radix.Key) (u : Letters) (z : Request) (b : Bool) :=
  flag b + (bonus p.1 r z.2.2 +
    (total ((span p.1.1,p.2.2.2),z.1,u) + total ((span p.1.1,p.2.2.2),z.2.1,u)))

def combine (v : Visit × Letters) :=
  let n := span v.1.1.1.1
  let c := decode n v.1.2.1
  let a := total ((n,v.1.1.2.2.2),c.1.1,v.2)
  let b := total ((n,v.1.1.2.2.2),c.1.2.1,v.2)
  let w := bonusAt (v.1.1.1,v.1.2.2,c.1.2.2)
  positive (plus (flag c.2,plus (w,plus (a,b))))

def combineCode : Formula Bit combine := by
  fixed_formula [decodeCode,totalCode,bonusCode,positiveCode,plusCode]

def lower (p : Deck) (r : Radix.Key) := (encode (p,r,0,0)).1

def probe (z : Visit) :=
  Cost.bind (encode (z.1,z.2.2,0,0)) fun y => Cost.bind (combineCode.run (z,y)) ret

def accepts (p : Deck) (l : ℕ) (r : Radix.Key) : Prop :=
  let c := decode (span p.1.1) l
  value p r (lower p r) c.1 c.2 ≠ 0

theorem checkedVia {X Y Z : Type} {f : X × Y → Z} {p : X → Run Y}
    (h : Checked Bit (fun z => keep z (p z))) (q : Formula Bit f) :
    Checked Bit (fun z => keep z (Cost.bind (p z) fun y =>
      Cost.bind (q.run (z,y)) ret)) :=
  joinKeep (q := fun z y => Cost.bind (q.run (z,y)) ret) h
    (.bind q.check (.value (.split .fst .arg)))

theorem checkedProbe : Checked Bit (fun z => keep z (probe z)) := by
  have pre : Move Bit (fun z : Visit => (z.2,z.1,z.2.2,0,0)) := by certify_cost
  have post : Move Bit (fun z : (ℕ × Radix.Key) × Lookup => (z.2.1,z.1)) := by certify_cost
  exact checkedVia (checkedFocus pre post (fun _ => rfl) checkedEncode) combineCode

theorem probe_exact (z : Visit) : (probe z).1 = true ↔ accepts z.1 z.2.1 z.2.2 := by
  simp only [probe,Cost.bind,combineCode.value,ret,positive,zero,
    Bool.not_eq_true',decide_eq_false_iff_not,combine]
  rfl

theorem probe_bound : ∃ C : ℕ, ∀ {p}, Ready p → ∀ l r, (probe (p,l,r)).2 ≤ C*access p.1 := by
  obtain ⟨A,run⟩ := encode_spec
  obtain ⟨B,test⟩ := combineCode.bounded
  refine ⟨A+B+2,?_⟩
  intro p ok l r
  have a := (run ok r (0,0)).2
  have b := test ((p,l,r),(encode (p,r,0,0)).1)
  have pos : 0 < access p.1 := Nat.succ_pos _
  have := Nat.mul_le_mul_left B pos
  simp only [probe,Cost.bind,ret,Nat.add_mul]
  omega

theorem lower_spec {p} (h : Ready p) (r : Radix.Key) :
    Encoded p.1 p.2.2.1 r (0,0) (lower p r) := by
  obtain ⟨_,run⟩ := encode_spec
  exact (run h r (0,0)).1

end GMP.Near.Replay

/-!
# Numerical invariance inside an original cell

This includes the third-point term. The argument applies with
no truth or availability assumption on the sampled ranks.
-/

namespace GMP.Near.Replay

open GMP.Near.Bins (axis)
open GMP.Queries.Digit

variable {p : Deck} {d : Sheet} {r s : Radix.Key} {i j : ℕ}

def Equal (d : Sheet) (r s : Radix.Key) :=
  ∀ k < 4, Same d (axis r k) (axis s k)

theorem Equal.row (e : Equal p.1 r s) (h : Ready p) : lower p r = lower p s := by
  obtain ⟨x,l,u⟩ := lower_spec h r
  obtain ⟨y,q,v⟩ := lower_spec h s
  have eq : x = y :=
    Prod.ext (Order.identity h.sorted l.1 q.1 (e 0 (by decide)))
      (Prod.ext (Order.identity h.sorted l.2.1 q.2.1 (e 1 (by decide)))
        (Prod.ext (Order.identity h.sorted l.2.2.1 q.2.2.1 (e 2 (by decide)))
          (Order.identity h.sorted l.2.2.2 q.2.2.2 (e 3 (by decide)))))
  rw [u,v,eq]

theorem Equal.supplement (e : Equal d r s) (j : ℕ) : bonus d r j = bonus d s j := by
  unfold bonus
  by_cases pos : j = 0
  · simp [pos]
  by_cases le : j ≤ 2*d.1
  · have hi : j-1 < 2*d.1 := by omega
    have a : single (true,extra d (j-1),r.1) = single (true,extra d (j-1),s.1) :=
      extra_same (e 0 (by decide)) hi
    have b : single (true,extra d (j-1),r.2.1) = single (true,extra d (j-1),s.2.1) :=
      extra_same (e 1 (by decide)) hi
    have c : single (true,extra d (j-1),r.2.2.1) = single (true,extra d (j-1),s.2.2.1) :=
      extra_same (e 2 (by decide)) hi
    have f : single (true,extra d (j-1),r.2.2.2) = single (true,extra d (j-1),s.2.2.2) :=
      extra_same (e 3 (by decide)) hi
    simp only [pos,le,↓reduceIte,← sum_lower,Short.four,List.map_cons,List.map_nil,a,b,c,f]
  simp [pos,le]

theorem Equal.accept (e : Equal p.1 r s) (h : Ready p) (l : ℕ) :
    accepts p l r ↔ accepts p l s := by
  simp only [accepts,value,e.row h]
  rw [e.supplement]

def testAt (d : Sheet) (j : ℕ) := (j%4,cut d (j/4))

theorem equal_of_tests (z : ∀ j < 96*d.1, let u := testAt d j
    axis r u.1 < u.2 ↔ axis s u.1 < u.2) : Equal d r s := by
  intro k hk i hi
  unfold width at hi
  have m := z (4*i+k) (by omega)
  simpa only [testAt,Nat.mul_add_mod,Nat.mod_eq_of_lt hk,
    Nat.mul_add_div (by decide : 0 < 4),Nat.div_eq_of_lt hk,Nat.add_zero] using m

theorem Prefix.tests {f : Sheet} (h : Prefix d f) (hj : j < 96*d.1) :
    testAt d j = testAt f j := by
  rw [testAt,testAt,h.same (by unfold width; omega : j/4 < width d)]

end GMP.Near.Replay

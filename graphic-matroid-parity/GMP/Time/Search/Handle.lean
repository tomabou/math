import GMP.Time.Search.PickToken

/-!
# The table test for one pair at one node

The Boolean result has two fields, whether to handle this pair here
and the value of the first-coordinate bit. Combining the latter with
the second-coordinate bit is a single Boolean exclusive disjunction.
-/

namespace GMP.Search.Geometry

open GMP.Reduction.ArrayCode GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit

def answer (s : Store) (N i : ℕ) (a : Four) (c : ℕ) (y : Pattern) (k : TypeId) : Run Cell :=
  Cost.bind (pick y.1 k.1) fun u =>
  branch (ret u.1) (fun _ => leafBit N c u.2) fun _ =>
  Cost.bind (decodeAt s i a y.2 c k.2) fun b => ret (true,b)

def matrix (s : Store) (N d i : ℕ) (y : Pattern) (k : TypeId) : Cell :=
  (answer s N i (cuts s d i y.1) (childAt s d i k.1) y k).1

def handles (s : Store) (N d i e : ℕ) (p : Ink) :=
  selected (tokens s d i p) (place s d i e) → childAt s d i (place s d i e) ≤ N

def accepts (u : Cell) (b : Bit) := u.1 = true ∧ flag (u.2 = true) + b ≠ 0

def checkCell (u : Cell) (b : Bool) :=
  Cost.bind (Cluster.xor u.2 b) fun w => Cost.conj u.1 w

theorem exprAnswer : Expr Bit (fun z : (((Store × ℕ) × Four) × ℕ) × ℕ × Pattern × TypeId =>
    answer z.1.1.1.1 z.2.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2.2.1 z.2.2.2) := by
  unfold answer
  apply letExpr
  · certify_cost [exprPick]
  apply Expr.branch
  · certify_cost
  · certify_cost [exprLeafBit]
  apply letExpr
  · exact .input (.pair (.fst (.fst (.fst .arg)))
      (.pair (.snd (.fst (.snd (.snd (.fst .arg)))))
        (.pair (.snd (.fst (.fst .arg))) (.snd (.snd (.snd (.snd (.fst .arg)))))))) exprDecodeAt
  certify_cost

theorem exprCheckCell : Expr Bit (fun z : Cell × Bool => checkCell z.1 z.2) := by
  unfold checkCell
  certify_cost

theorem checkCell_spec (u : Cell) (b : Bool) :
    ((checkCell u b).1 = true ↔ accepts u (flag (b = true))) ∧ (checkCell u b).2 ≤ 5 := by
  unfold accepts
  rcases u with ⟨a,c⟩
  cases a <;> cases c <;> cases b <;> decide

theorem answer_yes (s : Store) (N i : ℕ) (a : Four) (c : ℕ) (y : Pattern) (k : TypeId)
    (h : selected y.1 k.1) :
    let r := pick y.1 k.1
    let u := answer s N i a c y k
    u.1 = (leafBit N c r.1.2).1 ∧ u.2 ≤ 24 := by
  obtain ⟨price,iff,_⟩ := pick_spec y.1 k.1
  simp only [answer,Cost.bind,branch,ret,iff.mpr h,ite_true,leafBit_price]
  exact ⟨trivial,by omega⟩

theorem answer_no (s : Store) (N i : ℕ) (a : Four) (c : ℕ) (y : Pattern) (k : TypeId)
    (h : ¬ selected y.1 k.1) :
    let r := decodeAt s i a y.2 c k.2
    let u := answer s N i a c y k
    u.1 = (true,r.1) ∧ u.2 ≤ r.2+19 := by
  obtain ⟨price,iff,_⟩ := pick_spec y.1 k.1
  simp only [answer,Cost.bind,branch,ret,Bool.eq_false_iff.mpr (mt iff.mp h),Bool.false_eq_true,ite_false]
  exact ⟨trivial,by omega⟩

variable {s : Store} {p : Ink} {N K H d i j e c : ℕ} (L : Layout s N K H) (g : Incidence s N)
include L g

theorem answer_price (hc : c ≤ K) (i : ℕ) (a : Four) (y : Pattern) (k : TypeId) :
    (answer s N i a c y k).2 ≤ 3019 := by
  by_cases h : selected y.1 k.1
  · exact (answer_yes _ _ _ _ _ y k h).2.trans (by decide)
  have price := decodeAt_price L g hc i y.2 k.2 a
  exact (answer_no _ _ _ _ _ y k h).2.trans (Nat.add_le_add_right price _)

omit L g in
theorem answer_spec (s : Store) (N i : ℕ) (a : Four) (c : ℕ) (y : Pattern) (k : TypeId) (v : Bit)
    (yes : ∀ b, listed y.1 b → b/2 = k.1 → c ≤ N → flag ((low b).1 = true) = v)
    (no : ¬ selected y.1 k.1 → value (decodeAt s i a y.2 c k.2) = v) :
    let u := (answer s N i a c y k).1
    (u.1 = true ↔ (selected y.1 k.1 → c ≤ N)) ∧ (u.1 = true → flag (u.2 = true) = v) := by
  by_cases h : selected y.1 k.1
  · have found := (pick_spec y.1 k.1).2
    obtain ⟨atSlot,eq⟩ := found.2 (found.1.mpr h)
    rw [(answer_yes _ _ _ _ _ _ _ h).1]
    exact ⟨by rw [leafBit_flag]; simp [h], fun active => yes _ atSlot eq ((leafBit_flag _ _ _).mp active)⟩
  rw [(answer_no _ _ _ _ _ _ _ h).1]
  exact ⟨by simp [h],fun _ => no h⟩

theorem first_bit (hi : i ≤ K) (hp : validInk N p) (he : e ≤ N) (mem : owns s i e) (d : ℕ) :
    let u := matrix s N d i (pattern s d i p) (kind s d i e)
    (u.1 = true ↔ handles s N d i e p) ∧ (u.1 = true → flag (u.2 = true) = wash s p e) := by
  let y := pattern s d i p
  let k := kind s d i e
  apply answer_spec s N i (cuts s d i y.1) (childAt s d i k.1) y k (wash s p e)
  · exact fun _ memA eq small => pick_value L hi mem he small memA eq
  exact fun h => decodeAt_spec L g hi hp he mem h

theorem matrix_spec (hi : i ≤ K) (hp : validInk N p) (he : e ≤ N) (mem : owns s i e) (d f : ℕ) :
    accepts (matrix s N d i (pattern s d i p) (kind s d i e)) (wash s p f) ↔
      handles s N d i e p ∧ contact s (e,f) p ≠ 0 := by
  obtain ⟨handled,value⟩ := first_bit L g hi hp he mem d
  refine ⟨fun h => ⟨handled.mp h.1,?_⟩,fun h => ⟨handled.mpr h.1,?_⟩⟩
  · exact (by rw [← value h.1]; exact h.2 : wash s p e + wash s p f ≠ 0)
  rw [value (handled.mpr h.1)]
  exact h.2

end GMP.Search.Geometry


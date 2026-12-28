import GMP.Panels.Thick.Prefix
import GMP.Panels.Thick.Tables
import GMP.Panels.Thick.Static

/-!
# Sparse radix prefix structures

Each update pays for the radix. A query visits a bounded number of
digits when used with `range_bound`; binary digits give the alternate
polylogarithmic update and query costs.
-/

namespace GMP.Panels.Thick.Digits

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

variable {q : Bool} {d R v : ℕ}


open Grid

/-! A lane is a separate prefix array. In each radix range we record, for every
digit j, the aggregate over smaller digits. The value monoid is addition
for counting and maximum for predecessor queries. -/

def join (q : Bool) (a b : ℕ) := if q then max a b else a+b

@[simp] theorem join_zero (q : Bool) (a : ℕ) : join q a 0 = a := by
  cases q <;> simp [join]

@[simp] theorem zero_join (q : Bool) (a : ℕ) : join q 0 a = a := by
  cases q <;> simp [join]

theorem join_swap (q : Bool) (a b c : ℕ) :
    join q (join q a b) c = join q (join q a c) b := by
  cases q <;> simp only [join,Bool.false_eq_true,ite_false,ite_true] <;> omega

abbrev Cell := ℕ × ℕ × ℕ × ℕ

def space (d R n : ℕ) := n * d * n * R

def index (d R n : ℕ) (p : Cell) :=
  mix (mix (mix p.1 p.2.1 d) p.2.2.1 n) p.2.2.2 R

structure Fits (d R n : ℕ) (p : Cell) : Prop where
  lane : p.1 < n
  digit : p.2.1 < d
  start : p.2.2.1 < n
  bound : p.2.2.2 < R

theorem Fits.lt {p : Cell} (a : Fits d R n p) : index d R n p < space d R n :=
  mix_lt (mix_lt (mix_lt a.lane a.digit) a.start) a.bound

theorem Fits.inj {p p' : Cell} (a : Fits d R n p) (b : Fits d R n p') :
    index d R n p = index d R n p' ↔ p = p' := by
  simp only [index,mix_inj a.bound b.bound,mix_inj a.start b.start,mix_inj a.digit b.digit]
  obtain ⟨k,i,u,j⟩ := p
  obtain ⟨k',i',u',j'⟩ := p'
  simp [and_assoc]

def slot (R k x i j : ℕ) : Cell := (k,i,x/R^i/R,j)

theorem slot_fits (ok : k < n) (ix : x < n) (a : i < d) (b : j < R) :
    Fits d R n (slot R k x i j) :=
  ⟨ok,a,(Nat.div_le_self _ _).trans_lt ((Nat.div_le_self _ _).trans_lt ix),b⟩

def amend (q : Bool) (v : ℕ) (s : Sparse) (a : ℕ) :=
  put s a (join q (s.value a) v)

@[simp] theorem amend_size (q : Bool) (v : ℕ) (s : Sparse) (a : ℕ) :
    (amend q v s a).size = s.size := put_size _ _ _

theorem amend_value (q : Bool) (v : ℕ) (s : Sparse) {a : ℕ} (ha : a < s.size) (b : ℕ) :
    (amend q v s a).value b = join q (s.value b) (if a = b then v else 0) := by
  change Geo.read (put s a (join q (s.value a) v),b) = _
  rw [put_read ha]
  split
  next eq => subst b; rfl
  rw [join_zero]
  rfl

def stripe (q : Bool) (d R n k x v j : ℕ) (s : Sparse) (m : ℕ) :=
  Micro.sweep (fun i s => amend q (if x/R^i%R < j then v else 0) s
    (index d R n (slot R k x i j))) s m

def push (q : Bool) (d R n k x v : ℕ) (s : Sparse) (m : ℕ) :=
  Micro.sweep (fun j s => stripe q d R n k x v j s d) s m

def insert (q : Bool) (d R n k x v : ℕ) (s : Sparse) := push q d R n k x v s R

@[simp] theorem stripe_size (q : Bool) (d R n k x v j : ℕ) (s : Sparse) (m : ℕ) :
    (stripe q d R n k x v j s m).size = s.size := by
  induction m with
  | zero => rfl
  | succ m ih => rw [stripe,Micro.sweep,amend_size]; exact ih

@[simp] theorem push_size (q : Bool) (d R n k x v : ℕ) (s : Sparse) (m : ℕ) :
    (push q d R n k x v s m).size = s.size := by
  induction m with
  | zero => rfl
  | succ m ih => rw [push,Micro.sweep,stripe_size]; exact ih

@[simp] theorem insert_size (q : Bool) (d R n k x v : ℕ) (s : Sparse) :
    (insert q d R n k x v s).size = s.size := push_size _ _ _ _ _ _ _ _ _

end GMP.Panels.Thick.Digits

namespace GMP.Panels.Thick.Digits

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

variable {q : Bool} {d R v : ℕ}


def accepts (R k x : ℕ) (p : Cell) :=
  slot R k x p.2.1 p.2.2.2 = p ∧ x/R^p.2.1%R < p.2.2.2

instance (R k x : ℕ) (p : Cell) : Decidable (accepts R k x p) := by
  unfold accepts
  infer_instance

theorem step (q : Bool) (P : Prop) [Decidable P] (u m a v : ℕ) :
    join q (join q a (if u < m ∧ P then v else 0)) (if u = m ∧ P then v else 0) =
      join q a (if u < m+1 ∧ P then v else 0) := by
  by_cases hp : P
  · simp only [hp,and_true]; split_ifs <;> (first | omega | simp only [join_zero])
  simp [hp]

theorem step_match {p : Cell} :
    slot R k x i j = p ∧ x/R^i%R < j ↔ p.2.1 = i ∧ p.2.2.2 = j ∧ accepts R k x p := by
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,rfl,rfl,h⟩
  rintro ⟨rfl,rfl,e⟩
  exact e

theorem stripe_value {p : Cell} (size : space d R n ≤ s.size) (ok : k < n) (ix : x < n)
    (a : Fits d R n p) (lj : j < R) (lm : m ≤ d) :
    (stripe q d R n k x v j s m).value (index d R n p) = join q (s.value (index d R n p))
      (if p.2.1 < m ∧ p.2.2.2 = j ∧ accepts R k x p then v else 0) := by
  induction m with
  | zero => simp [stripe,Micro.sweep]
  | succ m ih =>
    have act := slot_fits ok ix lm lj
    change (amend q _ (stripe q d R n k x v j s m) _).value _ = _
    rw [amend_value _ _ _ (show index d R n (slot R k x m j) < (stripe q d R n k x v j s m).size by
      rw [stripe_size]; exact act.lt.trans_le size)]
    simp only [act.inj a,ih (by omega),← ite_and,step_match,step]

theorem push_value {p : Cell} (size : space d R n ≤ s.size) (ok : k < n) (ix : x < n)
    (a : Fits d R n p) (lm : m ≤ R) :
    (push q d R n k x v s m).value (index d R n p) = join q (s.value (index d R n p))
      (if p.2.2.2 < m ∧ accepts R k x p then v else 0) := by
  induction m with
  | zero => simp [push,Micro.sweep]
  | succ m ih =>
    have z : space d R n ≤ (push q d R n k x v s m).size := by rw [push_size]; exact size
    change (stripe q d R n k x v m (push q d R n k x v s m) d).value _ = _
    rw [stripe_value z ok ix a lm le_rfl,ih (by omega)]
    simp only [a.digit,true_and,step]

theorem insert_value {p : Cell} (size : space d R n ≤ s.size) (ok : k < n) (ix : x < n)
    (a : Fits d R n p) :
    (insert q d R n k x v s).value (index d R n p) = join q (s.value (index d R n p))
      (if accepts R k x p then v else 0) := by
  rw [insert,push_value size ok ix a le_rfl]
  simp only [a.bound,true_and]

end GMP.Panels.Thick.Digits

namespace GMP.Panels.Thick.Digits

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

variable {q : Bool} {d R v : ℕ}


def scan (q : Bool) (d R n j y : ℕ) (s : Sparse) (m : ℕ) :=
  Micro.sweep (fun i a => join q a (s.value
    (index d R n (slot R j y i (y/R^i%R))))) 0 m

def query (q : Bool) (d R n j y : ℕ) (s : Sparse) := scan q d R n j y s d

theorem empty (q : Bool) (d R n k y m : ℕ) : query q d R n k y (blank m) = 0 := by
  suffices ∀ a, scan q d R n k y (blank m) a = 0 from this d
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
    change join q (scan q d R n k y (blank m) a) 0 = 0
    rw [join_zero,ih]

theorem next_cut {a b : ℕ} (pos : 0 < R) (same : a/R = b/R) :
    a%R < b%R ↔ a < b := by
  have l := Nat.mod_add_div a R
  have r := Nat.mod_add_div b R
  rw [same] at l
  have := Nat.mod_lt a pos
  omega

theorem advance (q : Bool) (a : ℕ) (pos : 0 < R) :
    join q (join q a (if k = j ∧ x < y ∧ x/R^i = y/R^i then v else 0))
        (if accepts R k x (slot R j y i (y/R^i%R)) then v else 0) =
      join q a (if k = j ∧ x < y ∧ x/R^(i+1) = y/R^(i+1) then v else 0) := by
  simp only [accepts,slot,Prod.mk.injEq,true_and,and_true,pow_succ,← Nat.div_div_eq_div_mul]
  by_cases eq : k = j
  · by_cases e : x/R^i = y/R^i
    · simp [eq,e]
    by_cases f : x/R^i/R = y/R^i/R
    · have lt : x/R^i < y/R^i ↔ x < y :=
        ⟨fun h => lt_of_not_ge (fun le => h.not_ge (Nat.div_le_div_right le)),
         fun h => lt_of_le_of_ne (Nat.div_le_div_right h.le) e⟩
      simp only [eq,f,next_cut pos f,lt,e,true_and,and_true,and_false,ite_false,join_zero]
    simp [eq,e,f]
  simp [eq]

theorem scan_insert (size : space d R n ≤ s.size) (pos : 0 < R) (ok : k < n) (ix : x < n)
    (chk : j < n) (iy : y < n) (lim : m ≤ d) :
    scan q d R n j y (insert q d R n k x v s) m =
      join q (scan q d R n j y s m) (if k = j ∧ x < y ∧ x/R^m = y/R^m then v else 0) := by
  induction m with
  | zero =>
    simp only [scan,Micro.sweep,pow_zero,Nat.div_one]
    rw [ite_eq_right (by rintro ⟨_,lt,eq⟩; exact lt.ne eq),join_zero]
  | succ m ih =>
    have a := slot_fits chk iy lim (Nat.mod_lt (y/R^m) pos)
    change join q (scan q d R n j y (insert q d R n k x v s) m) _ = _
    rw [insert_value size ok ix a,ih (by omega)]
    generalize hb : s.value (index d R n (slot R j y m (y/R^m%R))) = b
    have er (u v w t : ℕ) :
        join q (join q u v) (join q w t) = join q (join q (join q u w) v) t := by
      cases q <;> simp only [join,ite_true,Bool.false_eq_true,ite_false] <;> omega
    rw [er,advance q _ pos,← hb]
    rfl

theorem query_insert (q : Bool) (size : space d R n ≤ s.size) (pos : 0 < R)
    (ok : k < n) (ix : x < n) (chk : j < n) (iy : y < n) (le : n ≤ R^d) (v : ℕ) :
    query q d R n j y (insert q d R n k x v s) =
      join q (query q d R n j y s) (if k = j ∧ x < y then v else 0) := by
  rw [query,scan_insert size pos ok ix chk iy le_rfl,
    Nat.div_eq_of_lt (ix.trans_le le),Nat.div_eq_of_lt (iy.trans_le le)]
  simp only [and_true,query]

end GMP.Panels.Thick.Digits

namespace GMP.Panels.Thick.Digits

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

variable {q : Bool} {d R v : ℕ}


abbrev Search := Sparse × ℕ × ℕ × ℕ × ℕ × ℕ

def width (x : Search) := x.2.1

def searchIndex (z : (Search × ℕ × ℕ) × ℕ) :=
  let a := z.1.1.2
  let d := a.1
  let R := a.2.1
  let n := a.2.2.1
  let k := a.2.2.2.1
  let x := a.2.2.2.2
  let i := z.1.2.1
  index d R n (k,i,x/z.2/R,x/z.2%R)

def found (q : Bool) (z : (Search × ℕ × ℕ) × ℕ) := join q z.1.2.2 z.2

def joined (q : Bool) : Formula Bit (fun z : ℕ × ℕ => join q z.1 z.2) := by
  cases q <;> simp only [join,ite_true,Bool.false_eq_true,ite_false,max_def] <;> fixed_formula

def compared (q : Bool) : Formula Bit (found q) :=
  Formula.focus (h := fun z : (Search × ℕ × ℕ) × ℕ => (z.1.2.2,z.2))
    (.pair (.snd (.snd (.fst .arg))) (.snd .arg)) (joined q)

def power {w : X → ℕ} {r i : X → ℕ} (r₀ : Code w r) (j : Code w i)
    (n : Code w w) : Code w (fun x => r x ^ (i x%(w x+1))) :=
  r₀.pow (j.mod (n.add (.number _ 1))) ((Poly.param w).mono fun _ =>
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))

def address : Code (fun z : Search × ℕ × ℕ => width z.1)
    (fun z => searchIndex (z,z.1.2.2.1 ^ (z.2.1%(width z.1+1)))) := by
  let factor : Code (fun z : Search × ℕ × ℕ => width z.1)
      (fun z => z.1.2.2.1 ^ (z.2.1%(width z.1+1))) :=
    power (.fixed _ (by fixed_formula)) (.fixed _ (by fixed_formula))
      (.fixed _ (by unfold width; fixed_formula))
  exact factor.after (g := searchIndex) (by unfold searchIndex index Grid.mix; fixed_formula)

def lookup (q : Bool) : Code width (fun z => query q z.2.1 z.2.2.1 z.2.2.2.1
    z.2.2.2.2.1 z.2.2.2.2.2 z.1) := by
  let length : Code width width := .fixed _ (by unfold width; fixed_formula)
  let probe := (address.atField (.fst (.fst .arg))).after (compared q)
  refine (length.loop (.param _) (.number _ 0) probe).cast ?_
  intro z
  apply Grid.swept
  intro i hi v
  unfold width at hi
  simp only [found,searchIndex,width,Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hi),slot]

def read (q : Bool) : Routine Bit Search (Sparse × ℕ) :=
  ⟨fun z => ((z.1,((lookup q).run z).1),((lookup q).run z).2),
   (lookup q).checked.output (.split .fst .arg)⟩

theorem read_value (q : Bool) (s : Sparse) (d R n k y : ℕ) :
    ((read q).run (s,d,R,n,k,y)).1 = (s,query q d R n k y s) :=
  congrArg (Prod.mk s) ((lookup q).value (s,d,R,n,k,y))

theorem read_price (q : Bool) :
    ∃ C e, ∀ s d R n k y, ((read q).run (s,d,R,n,k,y)).2 ≤ C*(d+1)^e := by
  obtain ⟨C,e,b⟩ := (lookup q).time
  exact ⟨C,e,fun s d R n k y => b (s,d,R,n,k,y)⟩

end GMP.Panels.Thick.Digits

namespace GMP.Panels.Thick.Digits

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

variable {q : Bool} {d R v : ℕ}


abbrev Change := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def depth (z : Change) := z.1

def radix (z : Change) := z.2.1

abbrev Tick := (Change × ℕ) × ℕ

def cell (z : Tick × ℕ) :=
  let a := z.1.1.1
  let j := z.1.1.2
  let i := z.1.2
  let d := a.1
  let R := a.2.1
  let n := a.2.2.1
  let k := a.2.2.2.1
  let x := a.2.2.2.2.1
  let v := a.2.2.2.2.2
  (index d R n (k,i,x/z.2/R,j),if x/z.2%R < j then v else 0)

def data : Code (fun z : Tick => depth z.1.1)
    (fun z => cell (z,radix z.1.1 ^ (z.2%(depth z.1.1+1)))) := by
  let factor : Code (fun z : Tick => depth z.1.1)
      (fun z => radix z.1.1 ^ (z.2%(depth z.1.1+1))) :=
    power (.fixed _ (by unfold radix; fixed_formula)) (.fixed _ (by fixed_formula))
      (.fixed _ (by unfold depth; fixed_formula))
  exact factor.after (g := cell) (by unfold cell index Grid.mix; fixed_formula)

def increment {w : X → ℕ} {p : X → ℕ × ℕ} (q : Bool) (z : Code w p) :
    Edit w (fun u => amend q (p u.1).2 u.2 (p u.1).1) := by
  let a := (z.left Sparse).map (g := Prod.fst) (by fixed_formula)
  let v := (z.left Sparse).map (g := Prod.snd) (by fixed_formula)
  exact .write (a.both (((a.atField (.snd .arg)).both v).map (joined q)))

def lines (q : Bool) : Edit (fun z : Change × ℕ => depth z.1)
    (fun z => stripe q z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2.1
      z.1.1.2.2.2.2.1 z.1.1.2.2.2.2.2 z.1.2 z.2 z.1.1.1) := by
  let len : Code (fun z : Change × ℕ => depth z.1) (fun z => depth z.1) :=
    .fixed _ (by unfold depth; fixed_formula)
  refine (Edit.loop len (.param _) (increment q data)).cast ?_
  intro z
  apply Grid.swept
  intro i hi s
  unfold depth at hi
  simp only [cell,depth,radix,slot,Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hi)]

def times : Code depth radix := .fixed _ (by unfold radix; fixed_formula)

def update (q : Bool) : Routine Bit (Change × Sparse) Sparse :=
  ⟨Edit.acted times (lines q),(Edit.checkedActed times (lines q)).output .snd⟩

theorem update_value (q : Bool) (d R n k x v : ℕ) (s : Sparse) :
    ((update q).run ((d,R,n,k,x,v),s)).1 = insert q d R n k x v s :=
  Edit.acted_eq times (lines q) ((d,R,n,k,x,v),s)

theorem update_price (q : Bool) :
    ∃ C e, ∀ d R n k x v s, ((update q).run ((d,R,n,k,x,v),s)).2 ≤ C*(d+1)^e*(R+1) := by
  obtain ⟨B,⟨C,e,b⟩,c⟩ := Edit.acted_price times (lines q)
  exact ⟨C,e,fun d R n k x v s =>
    (c ((d,R,n,k,x,v),s)).trans (Nat.mul_le_mul_right _ (b _))⟩

theorem range_bound (sh : Budget.Shape n m k) :
    Navigation.span n m ≤ (2^(Time.width n/8+1))^96 := by
  rw [← pow_mul]
  refine (Navigation.Cap sh).trans (Nat.pow_le_pow_right (by decide : 2 > 0) ?_)
  unfold Navigation.depth
  omega

end GMP.Panels.Thick.Digits

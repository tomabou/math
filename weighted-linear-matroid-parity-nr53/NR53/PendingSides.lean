import NR53.WindowProgram
import NR53.RepairDot

/-! W.6. One family of outer products. A list at each axis records all masks containing that axis, including zero coefficients. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows.Pending
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j l s w c : ℕ} {δ : ℝ} {u v : Mem Bool} {x y : Mem F}

abbrev Piece (F : Type) := ℕ × Grid Bool × Grid F × Grid F × Mem Ids

def blank : Piece F := (0,fun _ _ => false,fun _ _ => 0,fun _ _ => 0,fun _ => (0,fun _ => 0))

def view (n p s : ℕ) (d : Piece F) : Batch F :=
  (((n,p),s,d.1),d.2.1,d.2.2.1,d.2.2.2.1)

def names (d : Piece F) (i : ℕ) := d.2.2.2.2 i

structure Indexed (n : ℕ) (d : Piece F) : Prop where
  records : ∀ i < n, Lists (fun t => d.2.1 t i) d.1 (names d i)
  support : ∀ i < n, ∀ t < d.1, d.2.2.1 i t ≠ 0 → d.2.1 t i = true

def query (d : Piece F) (i j : ℕ) : F :=
  let a := names d i
  Repair.addF a.1 (fun t => d.2.2.1 i (a.2 t) * d.2.2.2.1 (a.2 t) j)

def coeff (u : Mem Bool) (x : Mem F) (i : ℕ) := if u i then x i else 0

def grow (n : ℕ) (d : Piece F) (u : Mem Bool) (x y : Mem F) : Piece F :=
  (d.1+1,store d.2.1 d.1 u,
    tab (fun _ => 0) n (fun i => store (d.2.2.1 i) d.1 (coeff u x i)),
    store d.2.2.2.1 d.1 y,
    tab (0,fun _ => 0) n (fun i => if u i then pushId d.1 (names d i) else names d i))

theorem indexed_blank : Indexed n (blank : Piece F) :=
  ⟨fun _ _ => by constructor <;> simp [names,blank],fun _ _ _ h => by simp [blank] at h⟩

@[simp] theorem query_blank : query (blank : Piece F) i j = 0 := by
  simp [query,names,blank,Repair.addF]

theorem records_step {a : Ids} (v : Lists u k a) {b : Bool}
    {g : Mem Bool} (h : ∀ t < k, u t = g t) (e : g k = b) :
    Lists g (k+1) (if b then pushId k a else a) := by
  have z : Lists g k a := by
    refine ⟨fun i m => ?_,fun t m w => v.all t m ((h _ m).trans w),v.inject⟩
    obtain ⟨p,q⟩ := v.valid _ m
    exact ⟨p,(h _ p).symm.trans q⟩
  split
  · exact z.push (e.trans (by assumption))
  · rename_i skip
    refine ⟨fun i m => ⟨Nat.lt_succ_of_lt (z.valid _ m).1,(z.valid _ m).2⟩,?_,z.inject⟩
    intro j m w
    have : j ≠ k := by rintro rfl;exact skip (e.symm.trans w)
    exact z.all _ (by omega) w

/-! The online read equals the corresponding unblocked product, for every prefix. The new column and row are appended exactly once. -/
section
variable {d : Piece F}

theorem names_grow (e : i < n) :
    names (grow n d u x y) i = if u i then pushId d.1 (names d i) else names d i :=
  by simp only [names,grow,tab_in _ _ e]

theorem Indexed.grow_step (h : Indexed n d) :
    Indexed n (grow n d u x y) := by
  constructor
  · intro i e
    rw [names_grow e]
    refine records_step (h.records i e) ?_ ?_
    · intro t a; simp [grow,store_other _ _ a.ne]
    · simp [grow]
  · intro i e t a
    change t < d.1+1 at a
    simp only [grow,tab_in _ _ e]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with v|v
    · rw [v,store_same,store_same]
      intro g
      by_contra k
      exact g (by simp [coeff,k])
    · rw [store_other _ _ v.ne,store_other _ _ v.ne]
      exact h.support i e t v

theorem Indexed.query_eq (h : Indexed n d) (e : i < n) :
    query d i j = dot d.2.2.1 d.2.2.2.1 d.1 i j := by
  exact list_all (h.records _ e)
    (fun t => d.2.2.1 i t * d.2.2.2.1 t j)
    (fun t b g => h.support i e t b (left_ne_zero_of_mul g))

theorem Indexed.query_grow (h : Indexed n d) (e : i < n) :
    query (grow n d u x y) i j = query d i j + coeff u x i * y j := by
  rw [h.grow_step.query_eq e,h.query_eq e]
  dsimp only [grow]
  simp only [dot,tab_in _ _ e]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last,Fin.val_castSucc,store_same]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [store_other _ _ t.isLt.ne,store_other _ _ t.isLt.ne]

theorem Indexed.read_length (h : Indexed n d) (q : Sparse n d.1 w d.2.1) (e : i < n) :
    (names d i).1 ≤ w := (list_card (h.records _ e)).le.trans (q i e)

theorem Indexed.close_value (h : Indexed n d) (q : Fit (view n p s d) c)
    (e : i < n) (g : j < p) :
    run (view n p s d) i j = query d i j :=
  (correct q.toSized q.toCovers e g).trans (h.query_eq e).symm

end

/-! Only the requested list is traversed by a query. Appending a factor uses two bounded passes, with fixed-cost element updates. -/
section
variable {z : X → Piece F} {row col len : X → ℕ}
  {mask : X → Mem Bool} {left right : X → Mem F}

theorem fixed_blank : Fixed F (fun _ : X => (blank : Piece F)) :=
  (Fixed.num 0).pair ((Fixed.bit false).empty.empty.pair
    ((Fixed.lit 0).empty.empty.pair ((Fixed.lit 0).empty.empty.pair
      ((Fixed.num 0).pair (Fixed.num 0).empty).empty)))

theorem fixed_view {s : X → ℕ} (a : Fixed F row) (b : Fixed F col)
    (v : Fixed F s) (q : Fixed F z) :
    Fixed F (fun i => view (row i) (col i) (s i) (z i)) :=
  ((a.pair b).pair (v.pair q.fst)).pair
    (q.snd.fst.pair (q.snd.snd.fst.pair q.snd.snd.snd.fst))

theorem query_paid (q : Fixed F z) (a : Fixed F row) (b : Fixed F col)
    (t : I → X) (h : Budget T) (e : ∀ i, ((names (z (t i)) (row (t i))).1:ℝ) ≤ T i) :
    Paid F t (fun i => query (z (t i)) (row (t i)) (col (t i))) T := by
  have h₁ := q.snd.snd.snd.snd.get a
  have w := Fixed.var (F:=F) (X:=X × ℕ)
  have j := (w.fst.seq h₁.snd).get w.snd
  have d := w.fst.seq q.snd.snd
  exact Repair.pay_addF h₁.fst (((d.fst.get (w.fst.seq a)).get j).mul
    ((d.snd.fst.get j).get (w.fst.seq b))) t h e

theorem grow_paid (l : Fixed F len) (q : Fixed F z) (r : Fixed F mask)
    (a : Fixed F left) (b : Fixed F right) (t : I → X) (h : Budget T)
    (e : ∀ i, (len (t i):ℝ) ≤ T i) :
    Paid F t (fun i => grow (len (t i)) (z (t i)) (mask (t i))
      (left (t i)) (right (t i))) T := by
  have w := Fixed.var (F:=F) (X:=X × ℕ)
  have d := w.fst.seq q
  have ok := (w.fst.seq r).get w.snd
  have k := d.snd.snd.snd.snd.get w.snd
  have f := ok.branch ((w.fst.seq a).get w.snd) (.lit 0)
  have u := l.payTab (Fixed.lit 0).empty ((d.snd.snd.fst.get w.snd).put d.fst f) t h e
  have v := l.payTab ((Fixed.num 0).pair (Fixed.num 0).empty)
    (ok.branch ((k.fst.inc (.num 1)).pair (k.snd.put k.fst d.fst)) k) t h e
  exact ((q.fst.inc (.num 1)).paid t h).pair
    (((q.snd.fst.put q.fst r).paid t h).pair
      (u.pair (((q.snd.snd.snd.fst.put q.fst b).paid t h).pair v)))

end

/-! Two families on one side of the matrix. The bit of a new outer product chooses exactly one family, so the two forests need only be laminar separately. -/
section

abbrev Half (F : Type) := Piece F × Piece F

def clean : Half F := (blank,blank)

def sumAt (D : Half F) (i j : ℕ) := query D.1 i j + query D.2 i j

def weight (D : Half F) := D.1.1 + D.2.1

def extend (n : ℕ) (D : Half F) (o : Bool) (u : Mem Bool) (x y : Mem F) : Half F :=
  let d := grow n (if o then D.1 else D.2) u x y
  if o then (d,D.2) else (D.1,d)

def Sound (n : ℕ) (D : Half F) := Indexed n D.1 ∧ Indexed n D.2

def Light (n w : ℕ) (D : Half F) :=
  Sparse n D.1.1 w D.1.2.1 ∧ Sparse n D.2.1 w D.2.2.1

def Families (n : ℕ) (D : Half F) :=
  NestedRows n D.1.1 D.1.2.1 ∧ NestedRows n D.2.1 D.2.2.1

variable {D : Half F} {o : Bool}

theorem clean_ok : Sound n (clean : Half F) := ⟨indexed_blank,indexed_blank⟩

@[simp] theorem sum_clean : sumAt (clean : Half F) i j = 0 := by
  simp [sumAt,clean]

theorem Sound.more (h : Sound n D) : Sound n (extend n D o u x y) := by
  cases o
  · exact ⟨h.1,h.2.grow_step⟩
  · exact ⟨h.1.grow_step,h.2⟩

@[simp] theorem weight_more :
    weight (extend n D o u x y) = weight D+1 := by
  cases o <;> simp [weight,extend,grow] <;> omega

theorem Sound.sum_more (h : Sound n D) (a : i < n) :
    sumAt (extend n D o u x y) i j = sumAt D i j + coeff u x i * y j := by
  cases o <;> simp only [extend,Bool.false_eq_true,↓reduceIte,sumAt,
    h.1.query_grow a,h.2.query_grow a] <;> abel

theorem fixed_clean : Fixed F (fun _ : X => (clean : Half F)) :=
  fixed_blank.pair fixed_blank

end

/-! Two-sided online representation. An assignment stores the requested scalar minus the pending contribution. Neither the masks nor their incidence lists change. -/
section

abbrev Board (F : Type) := Grid F × Half F × Half F

def start (B : Grid F) : Board F := (B,clean,clean)

def waiting (z : Board F) (i j : ℕ) := sumAt z.2.1 i j + sumAt z.2.2 j i
def read (z : Board F) (i j : ℕ) := z.1 i j + waiting z i j
def assign (z : Board F) (i j : ℕ) (a : F) : Board F :=
  (store z.1 i (store (z.1 i) j (a - waiting z i j)),z.2)

def Valid (n p : ℕ) (z : Board F) := Sound n z.2.1 ∧ Sound p z.2.2
def Short (n p w : ℕ) (z : Board F) := Light n w z.2.1 ∧ Light p w z.2.2
def Forest (n p : ℕ) (z : Board F) := Families n z.2.1 ∧ Families p z.2.2
def mass (z : Board F) := weight z.2.1 + weight z.2.2

variable {z : Board F} {r t : ℕ} {a : F} {B : Grid F}

theorem start_ok : Valid n p (start B) := ⟨clean_ok,clean_ok⟩

@[simp] theorem start_mass : mass (start B) = 0 := rfl

@[simp] theorem read_start : read (start B) i j = B i j := by
  simp [read,start,waiting]

theorem read_assign :
    read (assign z i j a) r t =
      if r = i ∧ t = j then a else read z r t := by
  by_cases u : r = i
  · subst r
    by_cases e : t = j
    · subst t;simp [read,waiting,assign]
    · simp [read,waiting,assign,store_other _ _ e,e]
  · simp [read,waiting,assign,store_other _ _ u,u]

end

/-! When the pivot is saved it already contains the effects of all earlier updates and assignments, including updates on the opposite side. The saved vector remains immutable. -/
section
variable {z : Board F} {o b : Bool} {r t : ℕ} {a : F}

def axis (b : Bool) (i j : ℕ) := if b then i else j
def span (n p : ℕ) (b : Bool) := axis b n p
def pick (z : Board F) (b : Bool) := if b then z.2.1 else z.2.2

def line (z : Board F) (b : Bool) (i j : ℕ) :=
  read z (axis b i j) (axis b j i)

def snapshot (n p : ℕ) (z : Board F) (b : Bool) (r : ℕ) :=
  tab 0 (span p n b) (line z b r)

def push (n p : ℕ) (z : Board F) (b o : Bool) (r : ℕ)
    (u : Mem Bool) (x : Mem F) : Board F :=
  let y := snapshot n p z b r
  let D := extend (span n p b) (pick z b) o u x y
  (z.1,if b then (D,z.2.2) else (z.2.1,D))

theorem Valid.more (h : Valid n p z) :
    Valid n p (Pending.push n p z b o r u x) := by
  cases b
  · exact ⟨h.1,h.2.more⟩
  · exact ⟨h.1.more,h.2⟩

@[simp] theorem mass_push : mass (push n p z b o r u x) = mass z + 1 := by
  cases b <;> simp [mass,push,pick] <;> omega

theorem Valid.read_push (h : Valid n p z) (e : i < n) (g : j < p) :
    read (push n p z b o r u x) i j = read z i j +
      coeff u x (axis b i j) * line z b r (axis b j i) := by
  cases b
  · simp only [push,Bool.false_eq_true,↓reduceIte,pick,snapshot,span,axis,read,waiting,
      h.2.sum_more g,tab_in _ _ e]
    abel
  · simp only [push,↓reduceIte,pick,snapshot,span,axis,read,waiting,h.1.sum_more e,
      tab_in _ _ g]
    abel

theorem axis_lt (b : Bool) (a : i < n) (t : j < p) :
    axis b i j < span n p b := by cases b;exact t;exact a

theorem line_inside (b : Bool) (a : i < span n p b) (t : j < span p n b) :
    axis b i j < n ∧ axis b j i < p := by
  cases b
  · exact ⟨t,a⟩
  · exact ⟨a,t⟩

end

end NR53.Windows.Pending

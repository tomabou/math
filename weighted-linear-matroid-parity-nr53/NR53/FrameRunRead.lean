import NR53.StackRunVisible
import NR53.LinearRunCopy
import NR53.DelayInstall

/-! Immutable scalar data for stack queries. The archived matrix of each record is retained as an opaque reference. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill.Fast.Frozen
open Finset Front Phys Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r : ℕ}
  {x : File F} {d : Table} {ι : Type*} {T : ι → ℝ}
variable {v : Ranges}

abbrev Node (F : Type) := Info F × ℕ × ℕ × ℕ × F
abbrev Row := ℕ × ℤ × ℕ
abbrev Bank (F : Type) := (ℕ × ℕ) × Mem (Node F) × Mem Row
abbrev Parts (F : Type) := SourceTable (Bank F) (Data F)

def stamp (F : Type) [Field F] : Scope.Cell F (Info F) :=
  .pair (.pair (.nat 0) (.int 0)) (.pair (.pair (.nat 0) (.nat 0))
    (.pair (.nat 0) (.pair (.nat 0) (.fld 0))))

def schema (F : Type) [Field F] : Scope.Seal F (Bank F) :=
  .pair (.one (.pair (.nat 0) (.nat 0)))
    (.pair (.vec (.pair (stamp F) (.pair (.nat 0) (.pair (.nat 0) (.pair (.nat 0) (.fld 0))))))
      (.vec (.pair (.nat 0) (.pair (.int 0) (.nat 0)))))

def node (q : Cache F) (k i : ℕ) : Node F :=
  let x := q.1.1.1
  let v := q.1.1.2
  let p := v.2.2 k i
  (q.2 k i,peak x (Runs.tip v.1 k),v.2.1 k i,p,delta x p i)

def row (q : Cache F) (o : ℕ) : Row :=
  ((length q.1.1.1 (o-1)).toNat,q.1.2 o)

def bank (q : Cache F) : Bank F :=
  let x := q.1.1.1
  let b := q.1.1.2.1.1
  ((x.width,b),Flat.image (zero F,0,0,0,0) (b+1) x.width (node q),
    tab (0,0,0) x.count (row q))

def extent (q : Cache F) := q.1.1.1.width*(q.1.1.2.1.1+1)+q.1.1.1.count
def speed (q : Cache F) := logFactor q.1.1.2.1.1
def pack (q : Cache F) : Parts F :=
  let x := q.1.1.1
  let r := x.data 0
  ((bank q,tab r x.count x.data),r,extent q,speed q)

def locked (q : Cache F) := (schema F).copy (extent q) (bank q)
def refs (q : Cache F) := borrow (pack q)
def atCell (y : Bank F) (k i : ℕ) := y.2.1 (y.1.1*k+i)

/-! Pointwise correctness of the copied backing on its three valid domains. -/
theorem row_lt (q : Cache F) (h : o < q.1.1.1.count) : o < extent q :=
  h.trans_le (Nat.le_add_left _ _)

theorem locked_size (q : Cache F) : (locked q).1 = (q.1.1.1.width,q.1.1.2.1.1) := rfl

theorem read_row (q : Cache F) (h : o < q.1.1.1.count) :
    (locked q).2.2 o = row q o := by
  simp only [locked,schema,Scope.Seal.copy,ite_eq_left (row_lt q h),bank,tab_in _ _ h]

theorem read_ref (q : Cache F) (h : o < q.1.1.1.count) :
    refs q o = q.1.1.1.data o := by
  change (if o < extent q then tab _ q.1.1.1.count _ o else _) = _
  rw [ite_eq_left (row_lt q h),tab_in _ _ h]

theorem read_node (q : Cache F) (h : k ≤ q.1.1.2.1.1) (e : i < q.1.1.1.width) :
    atCell (locked q) k i = node q k i := by
  have r := Nat.lt_succ_of_le h
  have t : q.1.1.1.width*k+i < extent q :=
    (Flat.valid r e).trans_le (Nat.le_add_right _ _)
  rw [atCell,locked_size]
  simp only [locked,schema,Scope.Seal.copy,ite_eq_left t,bank]
  exact Flat.read _ _ r e

/-! Reconstruct the state immediately before a push from one sample and two prefix sums. -/
def prior (y : Bank F) (i o : ℕ) (t : Node F) :=
  let a := t.2.2.1
  let p := t.2.2.2.1
  let c := if p < a then 0 else if p < o then t.2.2.2.2 else 0
  let e := y.2.2 o
  let b := y.2.2 a
  if a < o then
    jump i t.2.1 (o-a) e.1 (e.2.1-b.2.1) (e.2.2-b.2.2) c t.1
  else t.1

def coeff (o : ℕ) (t : Node F) :=
  if t.2.2.2.1 = o then t.2.2.2.2 else 0

theorem prior_eq (q : Cache F) (b : k < q.1.1.2.1.1) (e : i < q.1.1.1.width)
    (h : o < q.1.1.1.count) (l : q.1.1.2.2.1 k i ≤ o) :
    prior (locked q) i o (atCell (locked q) k i) =
    block q.1.1.1 q.1.1.2 q.1.2 k i o (q.2 k i) := by
  rw [read_node q b.le e]
  simp only [prior,node,read_row q h,read_row q (l.trans_lt h)]
  rfl

theorem coeff_eq (g : Good x v) (b : k < v.1.1) (e : i < x.width)
    (l : cut v.1 k ≤ o) (u : o < cut v.1 (k+1)) :
    coeff o (atCell (locked (cache x v)) k i) = delta x o i := by
  rw [read_node _ b.le e]
  change (if v.2.2 k i = o then delta x (v.2.2 k i) i else 0) = _
  split
  next h => rw [h]
  next h => exact (of_not_not (fun z => h (g.hit k b o l u i e z))).symm

/-! Fetch one frame by its ordinal within a certified interval, or return the missing frame at the sentinel. -/
def origin (y : Bank F) (i j k : ℕ) :=
  let t := atCell y k i
  t.2.2.1 + (j-t.1.2.1.1)

def record (r : Mem (Data F)) (y : Bank F) (i j k : ℕ) : FrameAt F :=
  let t := atCell y k i
  let o := origin y i j k
  let a := prior y i o t
  let d := coeff o t
  (a.2.1.2,a.1.1,d,r o,a.2.2.1,a.2.2.2.1,a.2.2.2.2+d)

def fetch (r : Mem (Data F)) (y : Bank F) (i j k : ℕ) : FrameAt F :=
  if k < y.1.2 then record r y i j k else missing F

theorem origin_bounds (g : Good x v) (e : i < x.width) (b : k < v.1.1)
    (s : depth x i (cut v.1 k) ≤ j) (u : j < depth x i (cut v.1 (k+1))) :
    let o := origin (locked (cache x v)) i j k
    v.2.1 k i ≤ o ∧ o < cut v.1 (k+1) := by
  intro o
  have a : o = v.2.1 k i + (j - depth x i (cut v.1 k)) := by
    unfold o origin
    rw [read_node _ b.le e]
    simp only [node,cache,g.sample_at e b.le,depth]
  have t := g.height_at b (g.partition.step _ b).le le_rfl e
  rw [t] at u
  omega

theorem fetch_eq (g : Good x v) (e : i < x.width) (b : k < v.1.1)
    (s : depth x i (cut v.1 k) ≤ j) (u : j < depth x i (cut v.1 (k+1))) :
    fetch (refs (cache x v)) (locked (cache x v)) i j k = atIndex (cache x v) i j k := by
  let q := cache x v
  let o := origin (locked q) i j k
  obtain ⟨l,h⟩ := origin_bounds g e b s u
  have w : o < x.count := h.trans_le (g.partition.upper b)
  have r := prior_eq q b e (o:=o) w l
  have t : coeff o (atCell (locked q) k i) = delta x o i := coeff_eq g b e ((g.inside k b i e).1.trans l) h
  have f : o = v.2.1 k i + (j - (q.2 k i).2.1.1) := by
    unfold o origin
    rw [read_node q b.le e]
    rfl
  have a : k < (locked q).1.2 := b
  rw [fetch,ite_eq_left a]
  unfold record
  dsimp only
  rw [r,t,read_ref q w,f,atIndex,ite_eq_left (show k < (cache x v).1.1.2.1.1 from b)]
  rfl

/-! Scalar operations for reading a sample, reconstructing a coefficient and accumulating the local prefix. -/
section
variable {X : Type} {y : X → Bank F} {i₀ j₀ k₀ o₀ : X → ℕ} {t : X → Node F}

theorem fixed_cell (h : Fixed F y) (u : Fixed F k₀) (w : Fixed F i₀) :
    Fixed F (fun z => atCell (y z) (k₀ z) (i₀ z)) :=
  h.snd.fst.get ((h.fst.fst.times u).inc w)

theorem fixed_coeff (h : Fixed F t) (o : Fixed F o₀) :
    Fixed F (fun z => coeff (o₀ z) (t z)) :=
  (h.snd.snd.snd.fst.eq o).by_test h.snd.snd.snd.snd (.lit 0)

theorem fixed_origin (h : Fixed F y) (u : Fixed F i₀) (w : Fixed F j₀) (b : Fixed F k₀) :
    Fixed F (fun z => origin (y z) (i₀ z) (j₀ z) (k₀ z)) := by
  have a := fixed_cell h b u
  exact a.snd.snd.fst.inc (w.dec a.fst.snd.fst.fst)

theorem fixed_prior (h : Fixed F y) (u : Fixed F i₀) (w : Fixed F o₀) (b : Fixed F t) :
    Fixed F (fun z => prior (y z) (i₀ z) (o₀ z) (t z)) := by
  have a := b.snd.snd.fst
  have p := b.snd.snd.snd.fst
  have d := b.snd.snd.snd.snd
  have c := (p.lt a).by_test (.lit 0) ((p.lt w).by_test d (.lit 0))
  have e := h.snd.snd.get w
  have l := h.snd.snd.get a
  have t := fixed_jump u b.snd.fst (w.dec a) e.fst
    (e.snd.fst.minus l.snd.fst) (e.snd.snd.dec l.snd.snd) c b.fst
  exact (a.lt w).by_test t b.fst

end

/-! Pay the constant part of the frame request and return an opaque retained matrix. -/
section

abbrev Call (F : Type) := (Bank F × ℕ) × ℕ
abbrev Hit (F : Type) := Call F × ℕ
def unit (y : Bank F) := logFactor y.1.2
theorem unit_pos (y : Bank F) : 1 ≤ unit y := logFactor_pos _

variable (a : ι → Hit F) (r : ι → Mem (Data F))

theorem make_record :
    Makes F r a (fun i => record (r i) (a i).1.1.1 (a i).1.1.2 (a i).1.2 (a i).2)
      (fun i => unit (a i).1.1.1) := by
  have z := Fixed.var (F:=F) (X:=Hit F)
  have y := z.fst.fst.fst
  have i := z.fst.fst.snd
  have k := z.snd
  have t := fixed_cell y k i
  have o := fixed_origin y i z.fst.snd k
  have b := fixed_prior y i o t
  have d := fixed_coeff t o
  have g := b.snd.snd
  have u := g.fst.pair (g.snd.fst.pair (g.snd.snd.add d))
  have h : ∀ i, 1 ≤ unit (a i).1.1.1 := fun _ => unit_pos _
  have p : Budget (fun i => (unit (a i).1.1.1:ℝ)) := fun i => by dsimp only;exact_mod_cast h i
  exact (Makes.fixed b.snd.fst.snd a r h).pair ((Makes.fixed b.fst.fst a r h).pair
    ((Makes.fixed d a r h).pair ((Makes.ref (o.paid a p) r h).pair (Makes.fixed u a r h))))

theorem make_fetch :
    Makes F r a (fun i => fetch (r i) (a i).1.1.1 (a i).1.1.2 (a i).1.2 (a i).2)
      (fun i => unit (a i).1.1.1) := by
  have z := Fixed.var (F:=F) (X:=Hit F)
  have h : ∀ i, 1 ≤ unit (a i).1.1.1 := fun _ => unit_pos _
  have p : Budget (fun i => (unit (a i).1.1.1:ℝ)) := fun i => by dsimp only;exact_mod_cast h i
  have t := (z.snd.lt z.fst.fst.fst.fst.snd).paid a p
  have w := Makes.fixed ((blank_cost (F:=F)).snd.snd.get (.num 0)) a r h
  exact (Makes.branch h t (make_record a r) w).congr (by intro i;simp only [fetch,missing,decide_eq_true_iff])

end

/-! All depths, including out-of-range calls, agree with the conventional stack. -/
def testAt (y : Bank F) (i j k : ℕ) :=
  if decide (k < y.1.2) then decide (j < (atCell y (k+1) i).1.2.1.1) else true

def which (y : Bank F) (i j : ℕ) := Bisect.boundary (testAt y i j) y.1.2
def lookup (r : Mem (Data F)) (y : Bank F) (i j : ℕ) :=
  fetch r y i j (which y i j)

def full (r : Mem (Data F)) (y : Bank F) (i : ℕ) : Pile F :=
  let t := (atCell y y.1.2 i).1
  (t.2.1.2,t.2.1.1,lookup r y i)

def stack (r : Mem (Data F)) (y : Bank F) (i : ℕ) :=
  if i < y.1.1 then full r y i else blankPile F

theorem which_eq (q : Cache F) (e : i < q.1.1.1.width) (j : ℕ) :
    which (locked q) i j = locate q.2 q.1.1.2.1.1 i j := by
  have h : testAt (locked q) i j = test q.2 q.1.1.2.1.1 i j := by
    funext k
    rw [testAt,test,locked_size]
    by_cases b : k < q.1.1.2.1.1
    · rw [read_node q b e]
      rfl
    simp [b]
  rw [which,h,locked_size]
  rfl

theorem lookup_eq (g : Good x v) (e : i < x.width) (j : ℕ) :
    lookup (refs (cache x v)) (locked (cache x v)) i j = query (cache x v) i j := by
  rw [lookup,which_eq _ e,query]
  rcases lt_or_ge j (depth x i x.count) with h|h
  · obtain ⟨b,l,u⟩ := g.owner e h
    exact fetch_eq g e b l u
  simp only [cache,fetch,atIndex,locked_size,g.locate_end e h,lt_self_iff_false,↓reduceIte]

theorem stack_eq (g : Good x v) :
    stack (refs (cache x v)) (locked (cache x v)) = pile (cache x v) := by
  funext i
  rw [stack,locked_size,pile]
  by_cases h : i < x.width
  · have a := funext (lookup_eq g h)
    have t : i < (cache x v).1.1.1.width := h
    simp only [ite_eq_left t,full,locked_size,read_node _ le_rfl t,a]
    rfl
  have u : ¬i < (cache x v).1.1.1.width := h
  simp only [ite_eq_right u]

/-! The suspended read runs a paid binary search on the strictly copied boundary heights. -/
theorem pay_which (a : ι → Call F) :
    Paid F a (fun i => which (a i).1.1 (a i).1.2 (a i).2) (fun i => (unit (a i).1.1:ℝ)) := by
  have y := Fixed.var (F:=F) (X:=Call F × ℕ)
  have t := y.fst.fst.fst
  have u := fixed_cell t (y.snd.inc (.num 1)) y.fst.fst.snd
  have r := (y.snd.lt t.fst.snd).branch (y.fst.snd.lt u.fst.snd.fst.fst) (.bit true)
  have z := Fixed.var (F:=F) (X:=Call F)
  have k := Bisect.paid (a:=a) (f:=fun i => testAt (a i).1.1 (a i).1.2 (a i).2)
    (T:=fun _ => 1) (fun _ => le_rfl) z.fst.fst.fst.snd
    (r.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at k
  exact k

theorem make_lookup (a : ι → Call F) (r : ι → Mem (Data F)) :
    Makes F r a (fun i => lookup (r i) (a i).1.1 (a i).1.2 (a i).2)
      (fun i => unit (a i).1.1) :=
  (Paid.input.pair (pay_which a)).feed (make_fetch _ r)

theorem make_full (a : ι → Bank F × ℕ) (r : ι → Mem (Data F)) :
    Makes F r a (fun i => full (r i) (a i).1 (a i).2) (fun i => unit (a i).1) := by
  have z := Fixed.var (F:=F) (X:=Bank F × ℕ)
  have y := (fixed_cell z.fst z.fst.fst.snd z.snd).fst.snd.fst
  have h : ∀ i, 1 ≤ unit (a i).1 := fun _ => unit_pos _
  exact (Makes.fixed y.snd a r h).pair ((Makes.fixed y.fst a r h).pair
    (Makes.array (f:=fun i => lookup (r i) (a i).1 (a i).2) h (make_lookup _ _)))

theorem make_stack (a : ι → Bank F × ℕ) (r : ι → Mem (Data F)) :
    Makes F r a (fun i => stack (r i) (a i).1 (a i).2) (fun i => unit (a i).1) := by
  have y := Fixed.var (F:=F) (X:=Bank F × ℕ)
  have h : ∀ i, 1 ≤ unit (a i).1 := fun _ => unit_pos _
  have p : Budget (fun i => (unit (a i).1:ℝ)) := fun i => by dsimp only;exact_mod_cast h i
  have t := (y.snd.lt y.fst.fst.fst).paid a p
  exact (Makes.branch h t (make_full a r) (Makes.fixed blank_cost a r h)).congr
    (by intro i;simp only [stack,decide_eq_true_iff])

end NR53.Branched.Refill.Fast.Frozen

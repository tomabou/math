import GMP.Panels.Word.Spine
import GMP.Graphic.Pivot
import Mathlib.Data.Nat.Log

/-!
# Persistent sequences of real line labels

Each internal node has two or three children of the same height.
The store is append-only. A reference records the height, the
number of letters, an address and one orientation bit. For a leaf
the address is the real line label itself.

Concatenating a shorter tree on the left descends the first-child
spine of the taller tree until the heights match. On the way back
up, a row of four children splits into two binary rows. Reversing
both inputs handles the other order of heights.
-/

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic


abbrev Ref := (ℕ × ℕ) × ℕ × Bool
abbrev Row := Ref × Ref × Ref
abbrev Store := Array Row

def nil : Ref := ((0,0),0,false)
def leaf (v : ℕ) : Ref := ((0,1),v,false)
abbrev ht (p : Ref) := p.1.1
abbrev len (p : Ref) := p.1.2
abbrev adr (p : Ref) := p.2.1
abbrev backwards (p : Ref) := p.2.2

def flip (p : Ref) : Ref := (p.1,adr p,!backwards p)
def mirror (r : Row) : Row := (flip r.2.2,flip r.2.1,flip r.1)

theorem flip_flip (p : Ref) : flip (flip p) = p := by simp [flip,adr,backwards]

theorem mirror_mirror (r : Row) : mirror (mirror r) = r := by simp [mirror,flip_flip]

def slot (A : Store) (p : Ref) : Row :=
  A[adr p]?.getD (nil,nil,nil)

def kids (A : Store) (p : Ref) := if backwards p then mirror (slot A p) else slot A p

theorem kids_flip (A : Store) (p : Ref) : kids A (flip p) = mirror (kids A p) := by
  have s : slot A (flip p) = slot A p := rfl
  rw [kids,kids,s,show backwards (flip p) = !backwards p from rfl]
  cases backwards p <;> simp [mirror_mirror]

def Extends (A B : Store) : Prop :=
  A.size ≤ B.size ∧ ∀ i < A.size, B[i]? = A[i]?

theorem Extends.refl (A : Store) : Extends A A := ⟨le_rfl,fun _ _ => rfl⟩

theorem Extends.trans {A B C : Store} (f : Extends A B) (g : Extends B C) : Extends A C :=
  ⟨f.1.trans g.1,fun i hi => (g.2 i (hi.trans_le f.1)).trans (f.2 i hi)⟩

theorem Extends.push (A : Store) (r : Row) : Extends A (A.push r) := by
  refine ⟨by simp,?_⟩
  intro i hi
  rw [Array.getElem?_push,ite_eq_right hi.ne]

theorem Extends.keep {A B : Store} {r : Ref} (f : Extends A B) (lt : adr r < A.size) :
    kids B r = kids A r := by
  simp only [kids,slot,f.2 _ lt]

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


inductive Solid (A : Store) : ℕ → Ref → List ℕ → Prop
  | one {p : Ref} : ht p = 0 → len p = 1 → Solid A 0 p [adr p]
  | two {h : ℕ} {p l m r : Ref} {x z : List ℕ} :
      ht p = h+1 → len p = (x++z).length → adr p < A.size →
      kids A p = (l,m,r) → Solid A h l x → len m = 0 → Solid A h r z →
      Solid A (h+1) p (x++z)
  | three {h : ℕ} {p l m r : Ref} {x y z : List ℕ} :
      ht p = h+1 → len p = (x++y++z).length → adr p < A.size →
      kids A p = (l,m,r) → Solid A h l x → Solid A h m y → Solid A h r z →
      Solid A (h+1) p (x++y++z)

def Maybe (A : Store) (h : ℕ) (p : Ref) (x : List ℕ) :=
  (len p = 0 ∧ x = []) ∨ Solid A h p x

theorem Solid.height (s : Solid A h p x) : ht p = h := by cases s <;> assumption

theorem Solid.size (s : Solid A h p x) : len p = x.length := by cases s <;> assumption

theorem Solid.weight (s : Solid A h p x) : 2^h ≤ x.length := by
  induction s with
  | one => simp
  | two _ _ _ _ _ _ _ a b =>
    rw [pow_succ,List.length_append]; omega
  | three _ _ _ _ _ _ _ a b c =>
    rw [pow_succ,List.length_append,List.length_append]; omega

theorem Solid.positive (s : Solid A h p x) : 0 < len p :=
  s.size.symm ▸ (pow_pos (by decide) _).trans_le s.weight

theorem Maybe.size (s : Maybe A h p x) : len p = x.length := by
  rcases s with ⟨zero,rfl⟩|a
  · exact zero
  exact a.size

theorem Maybe.empty (s : Maybe A h p x) (zero : len p = 0) : x = [] :=
  List.length_eq_zero_iff.mp (s.size.symm.trans zero)

theorem Maybe.full (s : Maybe A h p x) (nz : len p ≠ 0) : Solid A h p x :=
  s.resolve_left fun a => nz a.1

theorem Maybe.nil (A : Store) (h : ℕ) : Maybe A h nil [] := .inl ⟨rfl,rfl⟩

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


theorem Solid.lift (s : Solid A h p x) (f : Extends A B) : Solid B h p x := by
  induction s with
  | one a b => exact .one a b
  | two ht sz lt row _ zero _ l r =>
    exact .two ht sz (lt.trans_le f.1) ((f.keep lt).trans row) l zero r
  | three ht sz lt row _ _ _ l m r =>
    exact .three ht sz (lt.trans_le f.1) ((f.keep lt).trans row) l m r

theorem Maybe.lift (s : Maybe A h p x) (f : Extends A B) : Maybe B h p x :=
  s.imp_right fun a => a.lift f

theorem Solid.reverse (s : Solid A h p x) : Solid A h (flip p) x.reverse := by
  induction s with
  | one a b =>
    rw [List.reverse_singleton]
    exact .one a b
  | two depth sz lt row _ zero _ l r =>
    rw [List.reverse_append]
    refine .two depth ?_ lt ((kids_flip _ _).trans (congrArg mirror row)) r zero l
    simpa only [List.reverse_append,List.length_reverse] using!
      sz.trans List.length_reverse.symm
  | three depth sz lt row _ _ _ l m r =>
    have size := sz.trans List.length_reverse.symm
    rw [List.reverse_append,List.reverse_append,← List.append_assoc] at size ⊢
    exact .three depth size lt ((kids_flip _ _).trans (congrArg mirror row)) r m l

theorem Maybe.reverse (s : Maybe A h p x) : Maybe A h (flip p) x.reverse := by
  rcases s with ⟨zero,rfl⟩|a
  · exact .inl ⟨zero,rfl⟩
  exact .inr a.reverse

theorem Solid.atom {v : ℕ} : Solid A 0 (leaf v) [v] := .one rfl rfl

theorem Solid.unit (s : Solid A 0 p x) : x = [adr p] := by cases s; rfl

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


theorem Solid.children (s : Solid A (h+1) p x) :
    ∃ l m r a b c, kids A p = (l,m,r) ∧ x = a++b++c ∧
      Solid A h l a ∧ Maybe A h m b ∧ Solid A h r c := by
  cases s with
  | two _ _ _ row l zero r =>
    exact ⟨_,_,_,_,[],_,row,by simp,l,.inl ⟨zero,rfl⟩,r⟩
  | three _ _ _ row l m r =>
    exact ⟨_,_,_,_,_,_,row,rfl,l,.inr m,r⟩

def link (A : Store) (l m r : Ref) : Ref :=
  ((ht l+1,len l+len m+len r),A.size,false)

theorem linked (l : Solid A h p x) (m : Maybe A h q y) (r : Solid A h u z) :
    Solid (A.push (p,q,u)) (h+1) (link A p q u) (x++y++z) := by
  have depth : ht (link A p q u) = h+1 := congrArg Nat.succ l.height
  have size : len (link A p q u) = (x++y++z).length := by
    simp [link,len,← l.size,← m.size,← r.size,Nat.add_assoc]
  have inside : adr (link A p q u) < (A.push (p,q,u)).size := by simp [adr,link]
  have row : kids (A.push (p,q,u)) (link A p q u) = (p,q,u) := by
    simp [kids,slot,backwards,link,adr]
  have grows := Extends.push A (p,q,u)
  rcases m with ⟨zero,rfl⟩|mid
  · rw [List.append_nil] at size ⊢
    exact .two depth size inside row (l.lift grows) zero (r.lift grows)
  exact .three depth size inside row (l.lift grows) (mid.lift grows) (r.lift grows)

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


def reverseRef (p : Ref) : Run Ref :=
  Cost.bind (Cost.neg (backwards p)) fun b => ret (p.1,adr p,b)

theorem reverse_checked : Expr Bit reverseRef := by certify_cost

theorem reverse_eq (p : Ref) : reverseRef p = (flip p,2) := rfl

def fork (z : Store × Ref) : Run Row :=
  Cost.bind (Cost.read z.1 (adr z.2) (nil,nil,nil)) fun e =>
  branch (ret (backwards z.2))
    (fun _ =>
      Cost.bind (reverseRef e.2.2) fun l =>
      Cost.bind (reverseRef e.2.1) fun m =>
      Cost.bind (reverseRef e.1) fun r => ret (l,m,r))
    (fun _ => ret e)

theorem fork_checked : Expr Bit fork := by
  certify_cost [reverse_checked]

theorem fork_spec (A : Store) (p : Ref) : (fork (A,p)).1 = kids A p ∧ (fork (A,p)).2 ≤ 12 := by
  cases e : backwards p <;> simp [fork,reverse_eq,Cost.bind,branch,ret,e,Cost.read,kids,slot,mirror]

def make (z : Store × Row) : Run (Store × Ref) :=
  Cost.bind (Cost.add (ht z.2.1) 1) fun h =>
  Cost.bind (Cost.add (len z.2.1) (len z.2.2.1)) fun n =>
  Cost.bind (Cost.add n (len z.2.2.2)) fun size =>
  Cost.bind (Cost.size z.1) fun index =>
  let f := Cost.frame Cost.appendCell ((((h,size),index,false) : Ref),z)
  ((f.1.2,f.1.1),f.2)

theorem append_checked : Checked Bit (Cost.appendCell (Y := Row)) := by
  apply Checked.appendCell
  apply Cell.scalar
  certify_cost

theorem make_checked : Checked Bit make := by certify_cost [append_checked]

theorem make_eq (A : Store) (p q r : Ref) :
    make (A,p,q,r) = ((A.push (p,q,r),link A p q r),12) := rfl

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


abbrev Span := Ref × Ref
abbrev Pair := Store × Span

def Cover (A : Store) (h : ℕ) (e : Span) (x : List ℕ) :=
  ∃ a b, x = a ++ b ∧ Solid A h e.1 a ∧ Maybe A h e.2 b

theorem Cover.one (s : Solid A h p x) : Cover A h (p,nil) x :=
  ⟨x,[],(List.append_nil _).symm,s,Maybe.nil ..⟩

theorem Cover.two (l : Solid A h p x) (r : Solid A h q y) : Cover A h (p,q) (x++y) :=
  ⟨x,y,rfl,l,Or.inr r⟩

theorem linked_two (l : Solid A h p x) (r : Solid A h q y) :
    Solid (A.push (p,nil,q)) (h+1) (link A p nil q) (x++y) := by
  simpa only [List.append_nil] using linked l (Maybe.nil A h) r

def single (z : Store × Row) : Run Pair :=
  let y := make z
  ((y.1.1,y.1.2,nil),y.2)

theorem single_checked : Checked Bit single := by
  have step : Move Bit (fun z : Store × Ref => (z.1,z.2,nil)) := by certify_cost
  exact .output make_checked step

theorem single_eq (A : Store) (p q r : Ref) :
    single (A,p,q,r) = ((A.push (p,q,r),link A p q r,nil),12) := rfl

def double (z : (Store × Span) × Span) : Run Pair :=
  Cost.bind (Cost.frame make (z.2,z.1.1,z.1.2.1,nil,z.1.2.2)) fun t =>
  let r := Cost.frame make (t.2.2,t.2.1,t.1.1,nil,t.1.2)
  ((r.1.2.1,r.1.1,r.1.2.2),r.2)

theorem double_checked : Checked Bit double := by certify_cost [make_checked]

theorem double_eq (A : Store) (p q r u : Ref) :
    double ((A,p,q),r,u) =
      let B := A.push (p,nil,q)
      ((B.push (r,nil,u),link A p nil q,link B r nil u),25) := rfl

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


def balance (v : Span × Pair) : Run Pair :=
  let A := v.2.1
  let p := v.2.2.1
  let q := v.2.2.2
  let r := v.1.1
  let u := v.1.2
  branch (Cost.eq (len q) 0)
    (fun _ => single (A,p,r,u))
    (fun _ => branch (Cost.eq (len r) 0)
      (fun _ => single (A,p,q,u))
      (fun _ => double ((A,p,q),r,u)))

theorem balance_checked : Checked Bit balance := by
  certify_cost [single_checked,double_checked]

theorem balance_rules (l : Solid A h p x) (m : Maybe A h q y)
    (s : Maybe A h r z) (t : Solid A h u a) :
    let out := balance ((r,u),A,p,q)
    Extends A out.1.1 ∧ Cover out.1.1 (h+1) out.1.2 (x++y++z++a) ∧ out.2 ≤ 29 := by
  by_cases fst : len q = 0
  · simp only [balance,Cost.branch,Cost.eq,fst,decide_true,ite_true,single_eq,m.empty fst,
      List.append_nil]
    exact ⟨Extends.push _ _,.one (linked l s t),by decide⟩
  by_cases snd : len r = 0
  · simp only [balance,Cost.branch,Cost.eq,decide_eq_true_eq,ite_eq_right fst,
      ite_eq_left snd,single_eq,s.empty snd,List.append_nil]
    exact ⟨Extends.push _ _,.one (linked l m t),by decide⟩
  simp only [balance,Cost.branch,Cost.eq,decide_eq_true_eq,ite_eq_right fst,
    ite_eq_right snd,double_eq]
  let B := A.push (p,nil,q)
  have f : Extends A B := Extends.push A _
  have g := Extends.push B (r,nil,u)
  have left := (linked_two l (m.full fst)).lift g
  have right := linked_two ((s.full snd).lift f) (t.lift f)
  rw [List.append_assoc (x++y)]
  exact ⟨f.trans g,.two left right,by decide⟩

theorem balance_spec {e : Span} (l : Cover A h e x) (m : Maybe A h r y) (t : Solid A h u z) :
    let out := balance ((r,u),A,e)
    Extends A out.1.1 ∧ Cover out.1.1 (h+1) out.1.2 (x++y++z) ∧ out.2 ≤ 29 := by
  obtain ⟨a,b,rfl,left,mid⟩ := l
  exact balance_rules left mid m t

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


def leftmost (z : Pair) : Run (Pair × Span) :=
  Cost.bind (fork (z.1,z.2.2)) fun row => ret ((z.1,z.2.1,row.1),row.2)

theorem leftmost_checked : Checked Bit leftmost := by certify_cost [fork_checked]

theorem leftmost_spec (A : Store) (p q : Ref) :
    (leftmost (A,p,q)).1 = ((A,p,(kids A q).1),(kids A q).2) ∧
      (leftmost (A,p,q)).2 ≤ 13 := by
  obtain ⟨shape,cost⟩ := fork_spec A q
  simp only [leftmost,Cost.bind,ret,shape]
  exact ⟨trivial,by omega⟩

def pair (z : Pair) : Run Pair := ret z

theorem pair_checked : Checked Bit pair := Checked.value .arg

def carrying (z : Pair) : Run Pair :=
  Cost.bind (Cost.sub (ht z.2.2) (ht z.2.1)) fun d =>
  Spine.apply (nil,nil) leftmost pair balance (d,z)

theorem carry_checked : Checked Bit carrying := by
  have ch := Spine.checked (nil,nil) leftmost pair balance (by certify_cost)
    leftmost_checked pair_checked balance_checked
  have sub : Expr Bit (fun z : Pair => Cost.sub (ht z.2.2) (ht z.2.1)) := by certify_cost
  exact Checked.bind sub (Checked.input Move.swap ch)

def stages := Spine.recursor leftmost pair balance

theorem stages_spec (l : Solid A h p x) (r : Solid A (h+k) q y) :
    let out := stages k (A,p,q)
    Extends A out.1.1 ∧ Cover out.1.1 (h+k) out.1.2 (x++y) ∧ out.2 ≤ 44*k := by
  induction k generalizing A q y with
  | zero => exact ⟨.refl _,.two l r,le_refl 0⟩
  | succ k ih =>
    obtain ⟨a,b,c,f,g,j,row,rfl,left,mid,right⟩ := r.children
    obtain ⟨ext,cover,fee⟩ := ih l left
    obtain ⟨push,merged,cost⟩ := balance_spec cover (mid.lift ext) (right.lift ext)
    obtain ⟨shape,price⟩ := leftmost_spec A p q
    rw [row] at shape
    rw [stages,Spine.recursor]
    simp only [Cost.bind,shape]
    rw [← List.append_assoc x (f++g),← List.append_assoc x f]
    change (balance ((b,c),(stages k (A,p,a)).1)).2 ≤ 29 at cost
    exact ⟨ext.trans push,merged,by unfold stages at fee cost; omega⟩

theorem carrying_spec (l : Solid A i p x) (r : Solid A h q y) (le : i ≤ h) :
    let out := carrying (A,p,q)
    Extends A out.1.1 ∧ Cover out.1.1 h out.1.2 (x++y) ∧ out.2 ≤ 8+59*(h-i) := by
  have a := stages_spec (k := h-i) l ((Nat.add_sub_of_le le).symm ▸ r)
  rw [Nat.add_sub_of_le le] at a
  simp only [carrying,Cost.bind,Cost.sub,l.height,r.height,Spine.apply_eq]
  unfold stages at a
  exact ⟨a.1,a.2.1,by omega⟩

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


def cap (z : Pair) : Run (Store × Ref) :=
  branch (Cost.eq (len z.2.2) 0)
    (fun _ => ret (z.1,z.2.1))
    (fun _ => make (z.1,z.2.1,nil,z.2.2))

theorem cap_checked : Checked Bit cap := by certify_cost [make_checked]

structure Height (A : Store) (h : ℕ) (p : Ref) (x : List ℕ) : Prop where
  tree : Solid A (ht p) p x
  low : h ≤ ht p
  high : ht p ≤ h+1

theorem Solid.crown (s : Solid A k p x) (low : h ≤ k) (high : k ≤ h+1) :
    Height A h p x := by
  refine ⟨s.height.symm ▸ s,?_,?_⟩
  · rw [s.height]; exact low
  rw [s.height]; exact high

theorem cap_spec {e : Span} (l : Cover A h e x) :
    let out := cap (A,e)
    Extends A out.1.1 ∧ Height out.1.1 h out.1.2 x ∧ out.2 ≤ 14 := by
  obtain ⟨a,b,rfl,left,mid⟩ := l
  by_cases empty : len e.2 = 0
  · simp only [cap,Cost.branch,Cost.eq,ret,empty,decide_true,ite_true,
      mid.empty empty,List.append_nil]
    exact ⟨.refl _,left.crown le_rfl (Nat.le_succ _),by decide⟩
  simp only [cap,Cost.branch,Cost.eq,decide_eq_true_eq,ite_eq_right empty,make_eq]
  exact ⟨.push _ _,(linked_two left (mid.full empty)).crown (Nat.le_succ _) le_rfl,by decide⟩

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


def weld (z : Pair) : Run (Store × Ref) := Cost.bind (carrying z) cap

theorem weld_checked : Checked Bit weld := .pipe carry_checked cap_checked

theorem weld_spec (l : Solid A i p x) (r : Solid A h q y) (le : i ≤ h) :
    let out := weld (A,p,q)
    Extends A out.1.1 ∧ Height out.1.1 h out.1.2 (x++y) ∧ out.2 ≤ 23+59*(h-i) := by
  obtain ⟨ext,cover,fee⟩ := carrying_spec l r le
  obtain ⟨push,tree,cost⟩ := cap_spec cover
  exact ⟨ext.trans push,tree,by
    change (cap (carrying (A,p,q)).1).2 ≤ 14 at cost
    simp only [weld,Cost.bind]
    omega⟩

def returnRev (z : Store × Ref) : Run (Store × Ref) := Cost.frame reverseRef z

theorem returnRev_checked : Checked Bit returnRev := Checked.frame (.observe reverse_checked)

def weldRev (z : Pair) : Run (Store × Ref) :=
  Cost.bind (reverseRef z.2.2) fun r =>
  Cost.bind (reverseRef z.2.1) fun l =>
  Cost.bind (weld (z.1,r,l)) returnRev

theorem weldRev_checked : Checked Bit weldRev := by
  certify_cost [reverse_checked,weld_checked,returnRev_checked]

theorem weldRev_spec (l : Solid A h p x) (r : Solid A i q y) (le : i ≤ h) :
    let out := weldRev (A,p,q)
    Extends A out.1.1 ∧ Height out.1.1 h out.1.2 (x++y) ∧ out.2 ≤ 32+59*(h-i) := by
  obtain ⟨ext,proof,fee⟩ := weld_spec r.reverse l.reverse le
  have a := proof.tree.reverse
  rw [List.reverse_append,List.reverse_reverse,List.reverse_reverse] at a
  simp only [weldRev,reverse_eq,Cost.bind,returnRev,Cost.frame]
  exact ⟨ext,⟨a,proof.low,proof.high⟩,by omega⟩

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


structure Root (A : Store) (p : Ref) (x : List ℕ) : Prop where
  shape : Maybe A (ht p) p x
  zero : len p = 0 → ht p = 0

theorem Solid.root (s : Solid A h p x) : Root A p x :=
  ⟨.inr (s.height.symm ▸ s),fun bad => (s.positive.ne' bad).elim⟩

theorem Root.nil (A : Store) : Root A nil [] := ⟨Maybe.nil ..,fun _ => rfl⟩

theorem Root.leaf (A : Store) (v : ℕ) : Root A (Rope.leaf v) [v] := Solid.atom.root

theorem Root.lift (s : Root A p x) (f : Extends A B) : Root B p x := ⟨s.shape.lift f,s.zero⟩

theorem Root.reverse (s : Root A p x) : Root A (flip p) x.reverse :=
  ⟨s.shape.reverse,s.zero⟩

theorem Root.size (s : Root A p x) : len p = x.length := s.shape.size

theorem Root.depth (s : Root A p x) {N : ℕ} (le : x.length ≤ N) :
    ht p ≤ Nat.log 2 N := by
  by_cases z : len p = 0
  · rw [s.zero z]
    exact Nat.zero_le _
  have tree := s.shape.full z
  exact Nat.le_log_of_pow_le (by decide) (tree.weight.trans le)

end GMP.Panels.Rope

namespace GMP.Panels.Rope

open GMP.Cost GMP.Graphic

variable {A B C : Store} {p q r u v : Ref} {h i j k : ℕ}
  {x y z a b : List ℕ}


def join (z : Pair) : Run (Store × Ref) :=
  branch (Cost.eq (len z.2.1) 0)
    (fun _ => ret (z.1,z.2.2))
    (fun _ => branch (Cost.eq (len z.2.2) 0)
      (fun _ => ret (z.1,z.2.1))
      (fun _ => branch (Cost.le (ht z.2.1) (ht z.2.2))
        (fun _ => weld z) (fun _ => weldRev z)))

theorem join_checked : Checked Bit join := by certify_cost [weld_checked,weldRev_checked]

theorem join_spec (l : Root A p x) (r : Root A q y) :
    let out := join (A,p,q)
    Extends A out.1.1 ∧ Root out.1.1 out.1.2 (x++y) ∧ out.2 ≤ 38+59*(ht p + ht q) := by
  by_cases a : len p = 0
  · simp only [join,Cost.branch,Cost.eq,ret,a,decide_true,ite_true,l.shape.empty a,List.nil_append]
    exact ⟨.refl _,r,by omega⟩
  by_cases b : len q = 0
  · simp only [join,Cost.branch,Cost.eq,ret,decide_eq_true_eq,ite_eq_right a,ite_eq_left b,
      r.shape.empty b,List.append_nil]
    exact ⟨.refl _,l,by omega⟩
  simp only [join,Cost.branch,Cost.eq,Cost.le,decide_eq_true_eq,ite_eq_right a,ite_eq_right b]
  split
  · next le =>
    obtain ⟨ext,t,cost⟩ := weld_spec (l.shape.full a) (r.shape.full b) le
    exact ⟨ext,t.tree.root,by omega⟩
  next gt =>
    obtain ⟨ext,t,cost⟩ := weldRev_spec (l.shape.full a) (r.shape.full b) (le_of_not_ge gt)
    exact ⟨ext,t.tree.root,by omega⟩

end GMP.Panels.Rope

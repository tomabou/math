import GMP.Time.Search.CityPhase

/-!
# Fixed arity addresses for graph registers
-/

namespace GMP.Search.Street

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire City Indexing
open scoped Classical

variable {a : Station} {Z Z' : State} {i j c n d h k q b : ℕ} {u v : Signal}
  {α β γ : Pin} {lives : Signal → Prop} {x : Raw} {r : Bool}

def asIndex (p : ℕ × Bool) : Run ℕ := Cost.branch (ret p.2) (fun _ => ret 1) (fun _ => ret 0)

def asFlag (p : ℕ × ℕ) := Cost.eq p.2 1

def flagIndex : Codec Bool where
  size := fun _ => ret 2
  rank := asIndex
  unrank := asFlag
  valid _ _ := True
  work := 1
  scalar := .bit
  sized := .value .index (.lit .index 2)
  ranked := by unfold asIndex; certify_cost
  unranked := by unfold asFlag; certify_cost
  size_le _ := Nat.zero_le _
  rank_le t := by rcases t with ⟨_,_|_⟩ <;> simp [asIndex,Cost.branch,ret]
  unrank_le _ := le_rfl
  pos _ _ := by decide
  range _ x _ _ := by cases x <;> simp [asIndex,Cost.branch,ret]
  inverse _ x _ _ := by cases x <;> rfl
  legal _ _ _ _ := trivial

def two : Codec (ℕ × ℕ) := .product .radix .radix
def three : Codec Header := .product .radix two
def index : Codec Raw :=
  .product three (.product flagIndex (.product (.product (.product quadIndex .radix) two) .radix))

def Valid (b : ℕ) (p : Pin) := index.valid b p.raw

def address (b : ℕ) (p : Pin) := (index.rank (b,p.raw)).1
def capacity (b : ℕ) := (index.size b).1

theorem address_lt (pos : 0 < b) (m : Valid b α) :
    address b α < capacity b := index.range _ _ pos m

theorem distinct (pos : 0 < b) (m : Valid b α) (n : Valid b β) :
    address b α = address b β ↔ α = β := by
  refine ⟨fun e => Pin.injective ?_,fun e => by rw [e]⟩
  have w := index.inverse _ _ pos m
  unfold address at e
  rw [e] at w
  exact w.symm.trans (index.inverse _ _ pos n)

theorem flag_valid (i : ℕ) (r : Bool) : flagIndex.valid i r := trivial

theorem index_cost : index.work ≤ 800 := by decide

end GMP.Search.Street

/-!
# Scalar validation of each coordinate of a sparse address
-/

namespace GMP.Search.Street

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire City Indexing
open scoped Classical

variable {a : Station} {Z Z' : State} {i j c n d h k q b : ℕ} {u v : Signal}
  {α β γ : Pin} {lives : Signal → Prop} {x : Raw} {r : Bool}

structure Exam {T : Type} (f : Codec T) where
  test : ℕ × T → Run Bool
  price : ℕ
  checked : Expr Bit test
  spec : ∀ n t, ((test (n,t)).1 = true ↔ f.valid n t) ∧ (test (n,t)).2 ≤ price

namespace Exam

def basic : Exam .radix where
  test z := Cost.lt z.2 z.1
  price := 1
  checked := by certify_cost
  spec n t := ⟨decide_eq_true_eq .. |>.to_iff,le_rfl⟩

def skip : Exam flagIndex where
  test _ := ret true
  price := 0
  checked := .value .bit (.lit .bit true)
  spec _ _ := ⟨iff_of_true rfl trivial,le_rfl⟩

variable {T U : Type} {f : Codec T} {g : Codec U} (s : Exam f) (t : Exam g)

def pass (z : ℕ × T × U) :=
  Cost.bind (s.test (z.1,z.2.1)) fun p =>
  Cost.bind (t.test (z.1,z.2.2)) fun q =>
  Cost.conj p q

theorem pass_expr : Expr Bit (pass s t) := by
  unfold pass
  certify_cost [s.checked,t.checked]

def pair : Exam (f.product g) where
  test := pass s t
  price := s.price + t.price + 3
  checked := pass_expr s t
  spec n x := by
    obtain ⟨h,e⟩ := s.spec n x.1
    obtain ⟨w,v⟩ := t.spec n x.2
    simp only [pass,Cost.bind,Cost.conj,Bool.and_eq_true,h,w]
    exact ⟨Iff.rfl,by omega⟩

end Exam

def inspect : Exam index :=
  let m := Exam.pair .basic .basic
  let t := Exam.pair .basic m
  let f := Exam.pair .basic t
  Exam.pair t (.pair .skip (.pair (.pair (.pair f .basic) m) .basic))

theorem inspect_price : inspect.price ≤ 60 := by decide

end GMP.Search.Street

/-!
# Uniform numeric bound for every terminal and reachable relay
-/

namespace GMP.Search.Street

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire City Indexing
open scoped Classical

variable {a : Station} {Z Z' : State} {i j c n d h k q b : ℕ} {u v : Signal}
  {α β γ : Pin} {lives : Signal → Prop} {x : Raw} {r : Bool}

/-- The radius need only include the terminal range, the directory
dimensions and the finite selector metadata. -/
structure Radius (a : Station) (lives : Signal → Prop) (b : ℕ) : Prop where
  terms : ∀ ⦃u⦄, lives u → u.id < b
  sites : a.K < b
  rows : Depot.volume a.g ≤ b
  types : a.tab.1 ≤ b
  lifts : a.lifts+3 ≤ b
  digits : 2048 ≤ b

theorem Radius.pos (z : Radius a lives b) : 0 < b := Nat.zero_lt_of_lt z.sites

def RowOK (b : ℕ) (y : Pattern) :=
  y.1.1 < b ∧ y.1.2.1 < b ∧ y.1.2.2.1 < b ∧ y.1.2.2.2 < b ∧ y.2 < b

def ColOK (b : ℕ) (k : TypeId) := k.1 < b ∧ k.2 < b

theorem valid_iff :
    Valid b α ↔ (α.raw.1.1 < b ∧ α.raw.1.2.1 < b ∧ α.raw.1.2.2 < b) ∧
      RowOK b α.raw.2.2.1.1 ∧ ColOK b α.raw.2.2.1.2 ∧ α.raw.2.2.2 < b := by
  change ((α.raw.1.1 < b ∧ α.raw.1.2.1 < b ∧ α.raw.1.2.2 < b) ∧
    True ∧ ((((α.raw.2.2.1.1.1.1 < b ∧ α.raw.2.2.1.1.1.2.1 < b ∧
      α.raw.2.2.1.1.1.2.2.1 < b ∧ α.raw.2.2.1.1.1.2.2.2 < b) ∧ α.raw.2.2.1.1.2 < b) ∧
      ColOK b α.raw.2.2.1.2) ∧ α.raw.2.2.2 < b)) ↔ _
  simp only [RowOK,true_and,and_assoc]

variable {o : Office} {y : Pattern} {f : TypeId}

theorem Radius.pole (z : Radius a lives b) (p : lives u) : Valid b u.pin :=
  valid_iff.mpr ⟨⟨z.pos,z.terms p,z.pos⟩,⟨z.pos,z.pos,z.pos,z.pos,z.pos⟩,
    ⟨z.pos,z.pos⟩,z.pos⟩

theorem Radius.row (z : Radius a lives b) (w : Good a i o) (s : o.z.site.row y) :
    RowOK b y := by
  change ((y.1.1 < o.z.site.base ∧ y.1.2.1 < o.z.site.base ∧
    y.1.2.2.1 < o.z.site.base ∧ y.1.2.2.2 < o.z.site.base) ∧ y.2 < 2048) at s
  have p : o.z.site.base ≤ b := by rw [Site.base,w.film]; exact z.types
  exact ⟨s.1.1.trans_le p,s.1.2.1.trans_le p,s.1.2.2.1.trans_le p,
    s.1.2.2.2.trans_le p,s.2.trans_le z.digits⟩

theorem Radius.col (z : Radius a lives b) (w : Good a i o) (s : o.z.site.col f) :
    ColOK b f := by
  change f.1 < o.z.site.base ∧ f.2 < 4 at s
  have p : o.z.site.base ≤ b := by rw [Site.base,w.film]; exact z.types
  exact ⟨s.1.trans_le p,s.2.trans_le (le_trans (by decide : 4 ≤ 2048) z.digits)⟩

theorem Radius.group (z : Radius a lives b) (m : i ≤ a.K) (w : Good a i o)
    (s : o.z.site.live α) : (Wire.group α).1 < b ∧ (Wire.group α).2 < b := by
  have t : i = (Wire.group α).1 := w.site.symm.trans (City.live_pair s).2
  exact ⟨t.symm.trans_lt (m.trans_lt z.sites),
    s.home.2.trans_le ((w.counted.bound w.wired).trans z.rows)⟩

end GMP.Search.Street

/-!
# Every incoming path from a pole survives validation
-/

namespace GMP.Search.Street

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire City Indexing
open scoped Classical

variable {a : Station} {Z Z' : State} {i j c n d h k q b : ℕ} {u v : Signal}
  {α β γ : Pin} {lives : Signal → Prop} {x : Raw} {r : Bool}

theorem Radius.relay (z : Radius a lives b) (w : Roster a Z lives)
    (f : lives u) (d : a.visits u i) (m : Carries a Z u i α) : Valid b α := by
  have e := w.env.bound d
  have o := w.stable.good _ e
  have p := o.wired.valid _ (w.piece f d)
  obtain ⟨j,k⟩ := z.group e o (Site.energized m)
  have q := z.digits
  apply valid_iff.mpr
  cases α with
  | pole => exact False.elim m
  | port s n r σ t =>
    have t' := m.2.2.2
    have g : t < 32 := by
      rw [← t']
      exact (Atlas.tag_price ..).1
    exact ⟨⟨j,k,show 1 < b by omega⟩,⟨z.pos,z.pos,z.pos,z.pos,z.pos⟩,
      z.col o (m.2.2.1 ▸ p.col),show t < b by omega⟩
  | gate s n r y t =>
    have u : t < 34 := m.2.2.2.1
    exact ⟨⟨j,k,show 2 < b by omega⟩,z.row o m.2.2.1,⟨z.pos,z.pos⟩,
      show t < b by omega⟩
  | span s n r y t =>
    have y₀ : r < (Z.office i).z.site.height := m.2.2.1.1
    have l := z.lifts
    rw [o.height] at y₀
    have u : t < 1024 := m.2.2.2.2.1
    exact ⟨⟨j,k,show r+3 < b by omega⟩,z.row o m.2.2.2.1,⟨z.pos,z.pos⟩,
      show t < b by omega⟩

theorem Radius.reached (z : Radius a lives b) (w : Roster a Z lives)
    (f : lives u) (m : Reached a Z lives u α) : Valid b α := by
  rcases m with e|⟨i,d,t⟩|⟨v,q,_,e⟩
  · exact e.symm ▸ z.pole f
  · exact z.relay w f d t
  exact e.symm ▸ z.pole q

def Kept (b : ℕ) (R : Relation) : Relation :=
  fun p q => R p q ∧ Valid b p ∧ Valid b q

theorem Radius.cover (z : Radius a lives b) (w : Roster a Z lives)
    (p : lives u) (e : u.2.1 = true) (d : Path a Z u.pin α) :
    _root_.Relation.ReflTransGen (Kept b (Arcs a Z)) u.pin α := by
  have aux {β} (r : Path a Z u.pin β) : Reached a Z lives u β := by
    induction r with
    | refl => exact .inl rfl
    | tail _ h ih => exact ih.step w p e h
  induction d with
  | refl => exact .refl
  | tail a₀ h ih =>
    have t := aux a₀
    exact ih.tail ⟨h,z.reached w p t,z.reached w p (t.step w p e h)⟩

end GMP.Search.Street

/-!
# Forward and reverse order in each insertion batch
-/

namespace GMP.Search.Street

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire City Indexing
open scoped Classical

variable {a : Station} {Z Z' : State} {i j c n d h k q b : ℕ} {u v : Signal}
  {α β γ : Pin} {lives : Signal → Prop} {x : Raw} {r : Bool}

def order (q : ℕ × Raw) : Run ℕ :=
  let k := q.2.1.2.2
  let r := q.2.2.1
  Cost.branch (Cost.eq k 0)
    (fun _ => Cost.branch (ret r) (fun _ => ret 0) (fun _ => Cost.add q.1 5)) fun _ =>
  Cost.branch (Cost.eq k 1)
    (fun _ => Cost.branch (ret r) (fun _ => ret 3) (fun _ => ret 1)) fun _ =>
  Cost.branch (Cost.eq k 2)
    (fun _ => Cost.branch (ret r) (fun _ => ret 4) (fun _ => ret 2)) fun _ =>
  Cost.add k 2

theorem order_expr : Expr Bit order := by certify_cost

theorem order_spec (h : ℕ) (α : Pin) :
    (order (h,α.raw)).1 = City.phase h α ∧ (order (h,α.raw)).2 ≤ 7 := by
  cases α with
  | pole s => cases s <;> exact ⟨rfl,by simp [order,Cost.branch,Cost.eq,Cost.add,ret,Pin.raw]⟩
  | port _ _ s | gate _ _ s => cases s <;> exact ⟨rfl,by simp [order,Cost.branch,Cost.eq,ret,Pin.raw]⟩
  | span i j d =>
    have t : d+3 ≠ 1 := by omega
    have w : d+3 ≠ 2 := by omega
    simp [order,Cost.branch,Cost.eq,Cost.add,City.phase,Pin.raw,t,w]

def oriented {V : Type} (r : Bool) (P : V → V → Prop) (p q : V) :=
  if r then P q p else P p q

def side (r : Bool) (α : Pin) := if r then !(left α) else left α

def tier (h : ℕ) (r : Bool) (p : Pin) :=
  if r then h+5-City.phase h p else City.phase h p

def grade (z : (ℕ × Bool) × Raw) :=
  Cost.bind (order (z.1.1,z.2)) fun k =>
  Cost.branch (ret z.1.2)
    (fun _ => Cost.bind (Cost.add z.1.1 5) fun m => Cost.sub m k)
    (fun _ => ret k)

theorem grade_expr : Expr Bit grade := by certify_cost [order_expr]

theorem grade_spec (h : ℕ) (r : Bool) (p : Pin) :
    (grade ((h,r),p.raw)).1 = tier h r p ∧ (grade ((h,r),p.raw)).2 ≤ 12 := by
  obtain ⟨a,d⟩ := order_spec h p
  cases r <;> simp [grade,Cost.bind,Cost.branch,Cost.add,Cost.sub,ret,a,tier] <;> omega

end GMP.Search.Street

/-!
# From relay pins to checked sparse indices
-/

namespace GMP.Search.Street

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire City Indexing
open scoped Classical

variable {a : Station} {Z Z' : State} {i j c n d h k q b : ℕ} {u v : Signal}
  {α β γ : Pin} {lives : Signal → Prop} {x : Raw} {r : Bool}

abbrev Pair := ℕ × ℕ
abbrev Edges := Array Pair
abbrev Tag := Bool × Pair

def flip (r : Bool) (p q : ℕ) := if r then (q,p) else (p,q)

def move (w : Bool × ℕ × ℕ) : Run Pair :=
  Cost.branch (ret w.1) (fun _ => ret (w.2.2,w.2.1)) (fun _ => ret w.2)

def disabled : Tag := (false,0,0)

def encode (w : (ℕ × Bool) × Lane) : Run Tag :=
  let b := w.1.1
  let z := w.2
  Cost.bind (inspect.test (b,z.2.1)) fun f =>
  Cost.bind (inspect.test (b,z.2.2)) fun g =>
  Cost.bind (Cost.conj f g) fun h =>
  Cost.branch (Cost.conj z.1 h)
    (fun _ =>
      Cost.bind (index.rank (b,z.2.1)) fun p =>
      Cost.bind (index.rank (b,z.2.2)) fun q =>
      Cost.bind (move (w.1.2,p,q)) fun x => ret (true,x))
    (fun _ => ret disabled)

theorem move_expr : Expr Bit move := by certify_cost

theorem encode_expr : Expr Bit encode := by
  unfold encode disabled
  certify_cost [inspect.checked,index.ranked,move_expr]

theorem move_eq (r : Bool) (i j : ℕ) : move (r,i,j) = (flip r i j,1) := by
  cases r <;> rfl

def orientedPair (b : ℕ) (r : Bool) (p q : Pin) := flip r (address b p) (address b q)

attribute [local irreducible] inspect index

theorem encode_cost (b : ℕ) (r : Bool) (l : Lane) : (encode ((b,r),l)).2 ≤ 1732 := by
  have k (x : Raw) := (index.rank_le (b,x)).trans index_cost
  have z (x : Raw) := (inspect.spec b x).2.trans inspect_price
  simp only [encode,Cost.bind,Cost.conj,Cost.branch,ret,move_eq]
  have := z l.2.1
  have := z l.2.2
  have := k l.2.1
  have := k l.2.2
  split <;> omega

theorem encode_skip (b : ℕ) (r : Bool) : (encode ((b,r),Wire.skip)).1 = disabled := by
  simp only [encode,Cost.bind,Wire.skip,Cost.conj,Cost.branch,Bool.false_and,
    Bool.false_eq_true,ite_false,ret]

theorem encode_arrow (b : ℕ) (r : Bool) (p q : Pin) :
    (encode ((b,r),arrow p q)).1 =
      if Valid b p ∧ Valid b q then (true,orientedPair b r p q) else disabled := by
  have z (p : Pin) : (inspect.test (b,p.raw)).1 = true ↔ Valid b p :=
    (inspect.spec b p.raw).1
  simp only [encode,Cost.bind,arrow,Cost.conj,Cost.branch,Bool.true_and,
    Bool.and_eq_true,z]
  by_cases h : Valid b p ∧ Valid b q <;> simp only [h,true_and,ite_true,ite_false,move_eq,
    ret,orientedPair,address]

end GMP.Search.Street

/-!
# A linear pass removing disabled incidence records
-/

namespace GMP.Search.Street

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire City Indexing
open scoped Classical

variable {a : Station} {Z Z' : State} {i j c n d h k q b : ℕ} {u v : Signal}
  {α β γ : Pin} {lives : Signal → Prop} {x : Raw} {r : Bool}

abbrev Stage := (ℕ × Bool) × Edges

def write (z : Lane × Stage) : Run Stage :=
  Cost.bind (encode (z.2.1,z.1)) fun t =>
  Cost.branch (ret t.1)
    (fun _ => Cost.frame Cost.appendCell (z.2.1,z.2.2,t.2))
    (fun _ => ret z.2)

def gather := Each.run write Wire.skip

def pack (z : (ℕ × Bool) × Batch) : Run Edges :=
  Cost.bind (Cost.extend z 0 (0,0)) fun k =>
  Cost.bind (gather (k.1.2,k.1.1,k.2)) fun q =>
  ret q.2.2

theorem push_checked : Checked Bit (Cost.appendCell (Y:=Pair)) := .appendCell (.scalar (.pair .index .index))

theorem write_expr : Checked Bit write := by certify_cost [encode_expr,push_checked]

theorem gather_checked : Checked Bit gather := Each.checked lane_scalar write_expr _

theorem pack_checked : Checked Bit pack := by certify_cost [gather_checked]

def output (p : Tag) : List Pair := if p.1 then [p.2] else []

def packed (b : ℕ) (r : Bool) (l : List Lane) :=
  l.flatMap (fun e => output (encode ((b,r),e)).1)

attribute [local irreducible] encode

theorem one (b : ℕ) (r : Bool) (e : Lane) (a : Edges) :
    ∃ A d, write (e,(b,r),a) = (((b,r),A),d) ∧
      A.toList = a.toList ++ output (encode ((b,r),e)).1 ∧ d ≤ 1738 := by
  have w := encode_cost b r e
  generalize t : encode ((b,r),e) = u at w ⊢
  obtain ⟨⟨g,u⟩,f⟩ := u
  cases g
  · exact ⟨a,f+1+1,by rw [write,t]; rfl,by simp [output],by simp only at w; omega⟩
  exact ⟨a.push u,f+5+1,by rw [write,t]; rfl,by simp [output],by simp only at w; omega⟩

theorem sequence (b : ℕ) (r : Bool) (l : List Lane) (a : Edges) :
    ∃ A d, Each.applyAll write l ((b,r),a) = (((b,r),A),d) ∧
      A.toList = a.toList ++ packed b r l ∧ d ≤ 1739*l.length := by
  induction l generalizing a with
  | nil => exact ⟨a,0,rfl,by simp [packed],Nat.zero_le _⟩
  | cons e l ih =>
    obtain ⟨B,c,w,u,o⟩ := one b r e a
    obtain ⟨C,d,f,y,q⟩ := ih B
    refine ⟨C,c+d+1,?_,?_,?_⟩
    · rw [Each.applyAll,w]
      simp only [Cost.bind,f]
    · rw [y,u,List.append_assoc]
      rfl
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem pack_spec (b : ℕ) (r : Bool) (a : Batch) :
    (pack ((b,r),a)).1.toList = packed b r a.toList ∧
      (pack ((b,r),a)).2 ≤ 7+1742*a.size := by
  obtain ⟨A,d,h,k,w⟩ := sequence b r a.toList #[]
  simp only [Array.length_toList,List.nil_append] at k w
  simp only [pack,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,gather,Each.run_eq,h,ret]
  exact ⟨k,by omega⟩

end GMP.Search.Street

/-!
# An exact scalar edge list in either orientation
-/

namespace GMP.Search.Street

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire City Indexing
open scoped Classical

variable {a : Station} {Z Z' : State} {i j c n d h k q b : ℕ} {u v : Signal}
  {α β γ : Pin} {lives : Signal → Prop} {x : Raw} {r : Bool}

abbrev Links := ℕ → ℕ → Prop

def image (b : ℕ) (r : Bool) (P : Relation) : Links :=
  fun i j => ∃ p q, Valid b p ∧ Valid b q ∧ oriented r P p q ∧
    i = address b p ∧ j = address b q

def Lists (l : List Pair) (P : Links) :=
  ∀ i j, (i,j) ∈ l ↔ P i j

variable {P Q : Relation} {l : List Lane} {A : Batch}

theorem image_iff :
    image b r P i j ↔ ∃ p q, P p q ∧ Valid b p ∧ Valid b q ∧
      (i,j) = orientedPair b r p q := by
  cases r
  · simp only [image,oriented,orientedPair,flip,Bool.false_eq_true,ite_false,Prod.mk.injEq]
    exact exists_congr fun p => exists_congr fun q => by tauto
  simp only [image,oriented,orientedPair,flip,ite_true,Prod.mk.injEq]
  constructor
  · rintro ⟨p,q,v,w,m,e⟩
    exact ⟨q,p,m,w,v,e⟩
  rintro ⟨p,q,v,w,m,e⟩
  exact ⟨q,p,m,w,v,e⟩

theorem packed_bound (b : ℕ) (r : Bool) (l : List Lane) :
    (packed b r l).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    change (output _ ++ packed b r l).length ≤ _
    rw [List.length_append,List.length_cons]
    unfold output
    split <;> simp only [List.length_nil,List.length_cons] <;> omega

theorem listed (w : Bundle l P) (b : ℕ) (r : Bool) :
    Lists (packed b r l) (image b r P) := by
  intro i j
  rw [packed,List.mem_flatMap,image_iff]
  constructor
  · rintro ⟨t,m,v⟩
    by_cases e : t = Wire.skip
    · rw [e,encode_skip] at v
      exact False.elim (List.not_mem_nil v)
    obtain ⟨p,q,rfl,z⟩ := w.sound _ m e
    rw [encode_arrow] at v
    split at v
    next h => exact ⟨p,q,z,h.1,h.2,List.mem_singleton.mp v⟩
    exact False.elim (List.not_mem_nil v)
  rintro ⟨p,q,z,h,k,t⟩
  refine ⟨_,w.complete z,?_⟩
  rw [encode_arrow,ite_eq_left (And.intro h k)]
  exact List.mem_singleton.mpr t

theorem packed_spec (w : Bundle A.toList P) (b : ℕ) (r : Bool) :
    let t := pack ((b,r),A)
    Lists t.1.toList (image b r P) ∧ t.1.size ≤ A.size ∧ t.2 ≤ 7+1742*A.size := by
  obtain ⟨h,k⟩ := pack_spec b r A
  refine ⟨h.symm ▸ listed w b r,?_,k⟩
  simpa [← h] using packed_bound b r A.toList

theorem image_size (pos : 0 < b) (m : image b r P i j) : i < capacity b ∧ j < capacity b := by
  obtain ⟨_,_,h,k,_,rfl,rfl⟩ := m
  exact ⟨address_lt pos h,address_lt pos k⟩

end GMP.Search.Street


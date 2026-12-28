import GMP.Time.Search.StreetDocument

/-!
# Layer and age maps on scalar register addresses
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

variable {L J : Links} {P Q : Relation}

abbrev Dimensions := ℕ × ℕ × Bool

def classify (z : Dimensions × ℕ) :=
  Cost.bind (index.unrank (z.1.1,z.2)) fun p => grade (z.1.2,p)

theorem classify_expr : Expr Bit classify := by
  certify_cost [index.unranked,grade_expr]

def rank (b h : ℕ) (r : Bool) (i : ℕ) := (classify ((b,h,r),i)).1

def used (a : Station) (Z : State) (lives : Signal → Prop) (b : ℕ) (i : ℕ) :=
  ∃ p, Known a Z lives p ∧ Valid b p ∧ i = address b p

noncomputable def pull {T : Type} [Inhabited T] (b : ℕ) (f : Pin → T) (i : ℕ) :=
  if q : ∃ p, Valid b p ∧ i = address b p then f q.choose else default

theorem pull_eq {T : Type} [Inhabited T] (z : 0 < b) (f : Pin → T) (m : Valid b α) :
    pull b f (address b α) = f α := by
  have y : ∃ p, Valid b p ∧ address b α = address b p := ⟨_,m,rfl⟩
  rw [pull,dite_eq_left y,← (distinct z m y.choose_spec.1).mp y.choose_spec.2]

noncomputable def time (Z : State) (lives : Signal → Prop) (b : ℕ) :=
  pull b (born Z lives)

noncomputable def facing (b : ℕ) (r : Bool) := pull b (side r)

attribute [local irreducible] index grade

theorem classify_spec (z : 0 < b) (t : Valid b α) (h : ℕ) (r : Bool) :
    rank b h r (address b α) = tier h r α ∧
      (classify ((b,h,r),address b α)).2 ≤ 813 := by
  have e := index.inverse _ _ z t
  have k := (index.unrank_le (b,address b α)).trans index_cost
  change (index.unrank (b,address b α)).1 = _ at e
  obtain ⟨l,d⟩ := grade_spec h r α
  simp only [rank,classify,Cost.bind,e,l]
  exact ⟨trivial,by omega⟩

theorem classify_limit (z : 0 < b) (d : used a Z lives b i) (r : Bool) :
    (classify ((b,h,r),i)).2 ≤ 813 := by
  obtain ⟨_,_,q,rfl⟩ := d
  exact (classify_spec z q _ _).2

theorem used_lt (z : 0 < b) (d : used a Z lives b i) : i < capacity b := by
  obtain ⟨_,_,q,rfl⟩ := d
  exact address_lt z q

end GMP.Search.Street

/-!
# A chronological directed graph with sparse names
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

variable {L J : Links} {P Q : Relation}

abbrev Chain (L : Links) := _root_.Relation.ReflTransGen L

structure System where
  dim : Dimensions
  on : ℕ → Prop
  link : Links
  birth : ℕ → ℕ
  left : ℕ → Bool

namespace System

variable (D : System)

def count := capacity D.dim.1
def tiers := D.dim.2.1+6
def level (i : ℕ) := (classify (D.dim,i)).1
def reaches := Chain D.link

structure Safe (c : ℕ) : Prop where
  on_bound : ∀ ⦃i⦄, D.on i → i < D.count
  phase : ∀ ⦃i⦄, D.on i → D.level i < D.tiers
  clock : ∀ ⦃i⦄, D.on i → D.birth i < c
  read : ∀ ⦃i⦄, D.on i → (classify (D.dim,i)).2 ≤ 813
  ends : ∀ ⦃i j⦄, D.link i j → D.on i ∧ D.on j
  along : ∀ ⦃i j⦄, D.link i j → D.left i = false → D.left j = false ∧ D.birth i ≤ D.birth j
  back : ∀ ⦃i j⦄, D.link i j → D.left j = true → D.left i = true ∧ D.birth j ≤ D.birth i
  tie : ∀ ⦃i j⦄, D.link i j → D.birth i = D.birth j → D.level i < D.level j

structure Grows (D' : System) (c : ℕ) (L : Links) : Prop where
  same : D'.dim = D.dim
  before : D.Safe c
  after : D'.Safe (c+1)
  old : ∀ ⦃i⦄, D.on i → D'.on i ∧ D'.birth i = D.birth i
  young : ∀ ⦃i⦄, D'.on i → D'.birth i < c → D.on i
  links : ∀ i j, D'.link i j ↔ D.link i j ∨ L i j
  date : ∀ ⦃i j⦄, L i j → D'.birth i = c ∨ D'.birth j = c

def blank (d : Dimensions) : System :=
  ⟨d,fun _ => False,fun _ _ => False,fun _ => 0,fun _ => false⟩

variable {D} {D' : System}

theorem safe_blank (d : Dimensions) (c : ℕ) : (blank d).Safe c := by
  constructor <;> simp [blank]

theorem initial (s : D.Safe 1) : (blank D.dim).Grows D 0 D.link := by
  refine ⟨rfl,safe_blank _ _,s,fun _ h => False.elim h,fun _ _ t => (Nat.not_lt_zero _ t).elim,
    fun _ _ => by simp [blank],?_⟩
  intro i j e
  exact .inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (s.clock (s.ends e).1)))

theorem Safe.forward (s : D.Safe c) (p : D.reaches i j) (w : D.left i = false) :
    D.left j = false ∧ D.birth i ≤ D.birth j := by
  induction p with
  | refl => exact ⟨w,le_rfl⟩
  | tail _ e ih =>
    obtain ⟨x,y⟩ := s.along e ih.1
    exact ⟨x,ih.2.trans y⟩

theorem Safe.arc (s : D.Safe c) (e : D.link i j) (m : D.reaches j k) :
    D.birth j ≤ max (D.birth i) (D.birth k) := by
  cases t : D.left j
  · exact (s.forward m t).2.trans (le_max_right _ _)
  exact (s.back e t).2.trans (le_max_left _ _)

end System

end GMP.Search.Street

/-!
# Constructing the chronological graph from either orientation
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

variable {L J : Links} {P Q : Relation}

noncomputable def model (b : ℕ) (r : Bool) (a : Station) (Z : State)
    (lives : Signal → Prop) : System :=
  ⟨(b,a.lifts,r),used a Z lives b,image b r (Arcs a Z),time Z lives b,facing b r⟩

theorem ends (w : Roster a Z lives) (e : oriented r (Arcs a Z) α β) :
    Known a Z lives α ∧ Known a Z lives β := by
  cases r
  · exact w.ends e
  exact (w.ends e).symm

theorem along (w : Roster a Z lives) (e : oriented r (Arcs a Z) α β)
    (m : side r α = false) : side r β = false ∧ born Z lives α ≤ born Z lives β := by
  cases r
  · exact (w.ordered e).forward m
  simp [side] at m ⊢
  exact (w.ordered e).backward m

theorem back (w : Roster a Z lives) (e : oriented r (Arcs a Z) α β)
    (m : side r β = true) : side r α = true ∧ born Z lives β ≤ born Z lives α := by
  cases r
  · exact (w.ordered e).backward m
  simp [side] at m ⊢
  exact (w.ordered e).forward m

theorem step (w : Roster a Z lives) (e : oriented r (Arcs a Z) α β)
    (m : born Z lives α = born Z lives β) : tier a.lifts r α < tier a.lifts r β := by
  have t := w.limit (ends w e).1
  cases r
  · exact w.phase e m
  have l := w.phase e m.symm
  simp only [tier,ite_true]
  omega

theorem safe (w : Roster a Z lives) (z : Radius a lives b) (q : Dated a Z c) (r : Bool) :
    (model b r a Z lives).Safe c := by
  refine ⟨fun _ s => used_lt z.pos s,?_,?_,fun _ s => classify_limit z.pos s r,?_,?_,?_,?_⟩
  · rintro i ⟨p,h,t,rfl⟩
    change rank b a.lifts r _ < a.lifts+6
    rw [(classify_spec z.pos t _ _).1]
    have := w.limit h
    unfold tier
    split <;> omega
  · rintro i ⟨p,h,t,rfl⟩
    change pull b (born Z lives) _ < c
    rw [pull_eq z.pos _ t]
    exact h.early w q
  · rintro i j ⟨p,v,g,k,u,rfl,rfl⟩
    exact ⟨⟨_,(ends w u).1,g,rfl⟩,_,(ends w u).2,k,rfl⟩
  · rintro i j ⟨p,v,g,k,u,rfl,rfl⟩
    simp only [model,facing,time,pull_eq z.pos _ g,pull_eq z.pos _ k]
    exact along w u
  · rintro i j ⟨p,v,g,k,u,rfl,rfl⟩
    simp only [model,facing,time,pull_eq z.pos _ g,pull_eq z.pos _ k]
    exact back w u
  rintro i j ⟨p,v,g,k,u,rfl,rfl⟩
  change pull b (born Z lives) _ = pull b (born Z lives) _ →
    rank b a.lifts r _ < rank b a.lifts r _
  rw [pull_eq z.pos _ g,pull_eq z.pos _ k,(classify_spec z.pos g _ _).1,
    (classify_spec z.pos k _ _).1]
  exact step w u

end GMP.Search.Street

/-!
# A terminal insertion is a certified append-only edge update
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

variable {L J : Links} {P Q : Relation}

variable {X X' : Locker.Tickets} {Y Y' : Batch}

theorem earlier_live {s t : Site} (e : s.Prefix t) (h : t.live α)
    (m : s.tree.node (group α).2) : s.live α := by
  cases α with
  | pole => contradiction
  | port | gate => exact ⟨e.site.symm.trans h.1,m⟩
  | span => exact ⟨e.site.symm.trans h.1,m,(e.room m).mp h.2.2⟩

theorem earlier (e : Entry a u Z X Y Z' X' Y') (w' : Roster a Z' (post lives u))
    (k : Known a Z' (post lives u) α) (m : born Z' (post lives u) α < u.time) :
    Known a Z lives α := by
  rcases k with ⟨p,f|f,rfl⟩|⟨i,t,h⟩
  · exact .inl ⟨_,f,rfl⟩
  · rw [w'.date (.inr f),f] at m
    exact (lt_irrefl _ m).elim
  rw [e.stable.date t h] at m
  refine .inr ⟨_,t,earlier_live (e.extend _ t) h ?_⟩
  exact of_not_not fun d => m.ne (e.newRow _ t _ ⟨h.home,d⟩)

theorem image_union (e : ∀ p q, Q p q ↔ P p q ∨ Arcs a Z p q) (b : ℕ) (r : Bool) :
    ∀ i j, image b r Q i j ↔ image b r P i j ∨ image b r (Arcs a Z) i j := by
  intro i j
  rw [image_iff,image_iff,image_iff]
  constructor
  · rintro ⟨p,q,h,k⟩
    exact ((e _ _).mp h).imp (fun f => ⟨_,_,f,k⟩) (fun f => ⟨_,_,f,k⟩)
  rintro (⟨p,q,h,k⟩|⟨p,q,h,k⟩)
  · exact ⟨p,q,(e _ _).mpr (.inl h),k⟩
  exact ⟨p,q,(e _ _).mpr (.inr h),k⟩

theorem grows (e : Entry a u Z X Y Z' X' Y') (w : Roster a Z lives)
    (w' : Roster a Z' (post lives u)) (d : Dated a Z u.time) (z : Radius a lives b)
    (z' : Radius a (post lives u) b) (r : Bool) :
    ∃ P, Added Y Y' P ∧
      (model b r a Z lives).Grows (model b r a Z' (post lives u)) u.time (image b r P) := by
  obtain ⟨P,h,q₀,t⟩ := e.arcs
  refine ⟨P,h,rfl,safe w z d r,safe w' z' e.after r,?_,?_,?_,?_⟩
  · rintro i ⟨p,n,m,rfl⟩
    obtain ⟨k,f⟩ := e.remains w w' n
    refine ⟨⟨p,k,m,rfl⟩,?_⟩
    simp only [model,time,pull_eq z.pos _ m,f]
  · rintro i ⟨p,n,m,rfl⟩ l
    simp only [model,time,pull_eq z.pos _ m] at l
    exact ⟨p,earlier e w' n l,m,rfl⟩
  · intro i j
    exact (image_union (fun p q => (q₀ p q).trans or_comm) b r _ _).trans or_comm
  rintro i j ⟨p,v,m,n,g,rfl,rfl⟩
  simp only [model,time,pull_eq z.pos _ m,pull_eq z.pos _ n]
  have y : OnDay a u Z' p ∨ OnDay a u Z' v := by
    cases r
    · exact t _ _ g
    exact (t _ _ g).symm
  exact y.imp (fun p => (e.current w' p).2) (fun p => (e.current w' p).2)

end GMP.Search.Street

/-!
# Equivalence of terminal paths before and after address translation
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

variable {L J : Links} {P Q : Relation}

variable {X X' : Locker.Tickets} {Y Y' : Batch}

theorem path_back (z : 0 < b) (p : Valid b α) (q : Valid b β)
    (d : Chain (image b r P) (address b α) (address b β)) :
    _root_.Relation.ReflTransGen (oriented r P) α β := by
  generalize e : address b β = v at d
  induction d generalizing β with
  | refl =>
    rw [(distinct z q p).mp e]
  | @tail i j d h ih =>
    obtain ⟨m,n,t,u,g,rfl,rfl⟩ := h
    rw [(distinct z q u).mp e]
    exact (ih t rfl).tail g

theorem path_next (d : _root_.Relation.ReflTransGen (oriented r (Kept b P)) α β) :
    Chain (image b r P) (address b α) (address b β) := by
  induction d with
  | refl => exact .refl
  | @tail i j d h ih =>
    apply ih.tail
    cases r
    · exact ⟨i,j,h.2.1,h.2.2,h.1,rfl,rfl⟩
    exact ⟨i,j,h.2.2,h.2.1,h.1,rfl,rfl⟩

theorem paths_swap {R : Relation} {x y : Pin} :
    _root_.Relation.ReflTransGen (oriented true R) x y ↔
    _root_.Relation.ReflTransGen R y x := by
  constructor
  · intro d
    induction d with
    | refl => exact .refl
    | tail _ h ih => exact ih.head h
  intro d
  induction d with
  | refl => exact .refl
  | tail _ h ih => exact ih.head h

def pole (b : ℕ) (u : Signal) := address b u.pin

theorem exact (w : Roster a Z lives) (z : Radius a lives b) (p : lives u) (q : lives v)
    (s : u.2.1 = !r) (t : v.2.1 = r) :
    oriented r (Hits a) u v ↔
      (model b r a Z lives).reaches (pole b u) (pole b v) ∨ oriented r (Nearby a Z) u v := by
  cases r
  · change Hits a u v ↔ _ ∨ Nearby a Z u v
    rw [w.exact p q s t]
    refine or_congr ⟨fun h => path_next (r:=false) (z.cover w p s h),?_⟩ Iff.rfl
    exact fun h => path_back (P:=Arcs a Z) (r:=false) z.pos (z.pole p) (z.pole q) h
  change Hits a v u ↔ _ ∨ Nearby a Z v u
  rw [w.exact q p t s]
  refine or_congr ⟨fun h => path_next (r:=true) (paths_swap.mpr (z.cover w q t h)),?_⟩ Iff.rfl
  exact fun h => paths_swap.mp (path_back (r:=true) z.pos (z.pole p) (z.pole q) h)

end GMP.Search.Street

/-!
# Source and sink discipline after address translation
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

variable {L J : Links} {P Q : Relation}

variable {X X' : Locker.Tickets} {Y Y' : Batch}

theorem arc_tail (w : Roster a Z lives) (e : Arcs a Z α β)
    (h : α = u.pin) : u.2.1 = true := by
  cases w.edge.mp e with
  | start _ _ p _ => exact (congrArg left h).symm.trans p
  | link m n t =>
    have l := ((w.stable.good _ m).wired.good.active n t).1
    rw [h] at l
    exact False.elim l
  | stop p q _ g =>
    have l := w.assigned p q g
    rw [h] at l
    exact False.elim l

theorem arc_head (w : Roster a Z lives) (e : Arcs a Z α β)
    (h : β = u.pin) : u.2.1 = false := by
  cases w.edge.mp e with
  | start p q _ g =>
    have l := w.assigned p q g
    rw [h] at l
    exact False.elim l
  | link m n t =>
    have l := ((w.stable.good _ m).wired.good.active n t).2
    rw [h] at l
    exact False.elim l
  | stop _ _ p _ => exact (congrArg left h).symm.trans p

theorem no_entry (w : Roster a Z lives) (z : Radius a lives b)
    (p : lives u) (s : u.2.1 = !r) : ¬ (model b r a Z lives).link i (pole b u) := by
  rintro ⟨m,n,_,g,e,_,q⟩
  have d := ((distinct z.pos (z.pole p) g).mp q).symm
  cases r
  · exact Bool.false_ne_true ((arc_head w e d).symm.trans s)
  exact Bool.false_ne_true (s.symm.trans (arc_tail w e d))

theorem no_exit (w : Roster a Z lives) (z : Radius a lives b)
    (p : lives u) (t : u.2.1 = r) : ¬ (model b r a Z lives).link (pole b u) i := by
  rintro ⟨m,n,g,_,e,q,_⟩
  have d := ((distinct z.pos (z.pole p) g).mp q).symm
  cases r
  · exact Bool.false_ne_true (t.symm.trans (arc_tail w e d))
  exact Bool.false_ne_true ((arc_head w e d).symm.trans t)

theorem pole_inj (w : Roster a Z lives) (z : Radius a lives b)
    (p : lives u) (q : lives v) (e : pole b u = pole b v) : u = v :=
  w.keys p q ((distinct z.pos (z.pole p) (z.pole q)).mp e)

theorem pole_on (w : Roster a Z lives) (z : Radius a lives b)
    (p : lives u) (r : Bool) :
    (model b r a Z lives).on (pole b u) ∧
      (model b r a Z lives).birth (pole b u) = u.time :=
  ⟨⟨u.pin,.inl ⟨u,p,rfl⟩,z.pole p,rfl⟩,(pull_eq z.pos _ (z.pole p)).trans (w.date p)⟩

end GMP.Search.Street


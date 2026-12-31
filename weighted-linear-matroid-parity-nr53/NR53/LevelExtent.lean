import NR53.TrailKey
import NR53.LevelFirst
import NR53.PrefixCost

/-! An exposed component is a cell of the original history. Different components may have been opened to different depths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing

section
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}
variable [DecidableEq F] {x : Cabinet F} {d e : ℕ}
variable (p : Sound n x)

include p

variable {a₀ : Fin n → Fin n} {σ τ : Fin n → ℕ} {z : Key n}

structure Slice (x : Cabinet F) (σ : Fin n → ℕ) (h : Fin n → Pile F)
    (a : Fin n → Fin n) : Prop where
  depth : ∀ i, σ i ≤ Level.depth x i.val
  pile : ∀ i, Pile.Same (h i) (past x (σ i) i)
  pin : ∀ i, a i = head x i (σ i)
  group : ∀ i, fiber a (a i) = cell x (σ i) (a i)
  uniform : ∀ i k, a i = a k → σ i = σ k

theorem slice_zero : Slice x (fun _ : Fin n => 0) (piles n x) (currentPin n x) := by
  have w (i : Fin n) : i ∈ cell x 0 (currentPin n x i) := ⟨Nat.zero_le _,p.own i⟩
  exact ⟨fun _ => Nat.zero_le _,fun _ => Pile.Same.refl _,
    fun i => (cell_at p (w i)).1.symm,fun i => (first_cell p.own (w i)).2.symm,fun _ _ _ => rfl⟩

variable {a₁ : Fin n → Fin n}
def raised (σ : Fin n → ℕ) (a : Fin n → Fin n) (j : Fin n) :=
  fun i => if a i = j then σ i + 1 else σ i

variable (u : Slice x σ h a₀) (o : Split h h' a₀ a₁ j)
include u

theorem Slice.at_site (i : Fin n) : i ∈ cell x (σ i) (a₀ i) := by
  rw [u.pin]
  exact location p (u.depth i)

theorem Slice.own (i : Fin n) : a₀ (a₀ i) = a₀ i :=
  show a₀ i ∈ fiber a₀ (a₀ i) by
    rw [u.group]
    exact ((layers p.own p.order _).tree _ ⟨_,u.at_site p i⟩).here

theorem Slice.big (i : Fin n) :
    Level.big x i.val (σ i) = true ↔ IndexStack.wide (a₀ i) (fiber a₀ (a₀ i)) := by
  rw [big_iff p,and_iff_right (u.depth i),area p (u.depth i),← u.pin,← u.group]

end

/-! Opening the next plate shifts exactly the affected indices by one. The resulting pieces still refer to the original cabinet. -/
section
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
variable {K T V : Set (Fin n)} {k a c : Fin n}
variable [DecidableEq F] {x : Cabinet F} {d e : ℕ}
variable (p : Sound n x)

section

include p

variable {a₀ : Fin n → Fin n} {σ τ : Fin n → ℕ} {z : Key n}
variable {a₁ : Fin n → Fin n}
variable (u : Slice x σ h a₀) (o : Split h h' a₀ a₁ j)
include u o

omit p in
theorem Slice.room (b : a₀ i = j) : σ i + 1 ≤ Level.depth x i.val := by
  have e := (o.room i b).trans_eq (u.pile i).height
  rw [past_depth] at e
  omega

omit p in
theorem Slice.child (b : a₀ i = j) : i ∈ cell x (σ i+1) (a₁ i) := by
  refine ⟨u.room o b,?_⟩
  rw [← next_label,← (u.pile i).last (o.room i b)]
  exact o.head i b

theorem Slice.pull : Slice x (raised σ a₀ j) h' a₁ := by
  constructor
  · intro i
    rw [raised]
    split
    next b => exact u.room o b
    exact u.depth i
  · intro i
    rw [raised]
    split
    next b =>
      rw [past_lower]
      exact (o.prior i b).trans ((u.pile i).prev (o.room i b))
    next b => rw [(o.outside _ b).2];exact u.pile i
  · intro i
    rw [raised]
    split
    next b => exact (cell_at p (u.child o b)).1.symm
    next b => rw [(o.outside _ b).1];exact u.pin i
  · intro i
    rw [raised]
    split
    next b =>
      have m := (o.parent i).trans b
      rw [(layers p.own p.order _).part (u.at_site p i) (u.child o b),← u.group,← o.child m,b]
      have eq (k : Fin n) (a : a₀ k = j) :
          Pile.top (h k) = Pile.top (past x (σ i) k) := by
        rw [← u.uniform k i (a.trans b.symm)]
        exact (u.pile k).last (o.room _ a)
      ext k
      exact and_congr_right fun t => by rw [eq k t]
    next b =>
      rw [(o.outside _ b).1,(o.other (o.fixed _) b).2]
      exact u.group i
  intro i k e
  have g := (o.parent i).symm.trans ((congrArg a₀ e).trans (o.parent k))
  rw [raised,raised,g,u.uniform _ _ g]

end

/-! The keys remaining under an exposed sample are exactly the wide cells at or below the current depth of the corresponding pivot. -/
section

include p

variable {a₀ : Fin n → Fin n} {σ τ : Fin n → ℕ} {z : Key n}

theorem below (v : Seen h L j T a) (y : h = past x d) (l : L = cell x d j) :
    ∃ e ≥ d, T = cell x e a := by
  induction v generalizing d with
  | self => exact ⟨_,le_rfl,l⟩
  | @child h L T j k a room has _ ih =>
    subst h L
    obtain ⟨i,w⟩ := has
    have q := room i w.1
    rw [past_depth] at q
    have m : i ∈ cell x (d+1) k := by
      rw [children] at w
      exact ⟨by omega,w.2⟩
    obtain ⟨e,t,z⟩ := ih (past_lower _ _ _).symm
      ((layers p.own p.order _).part w.1 m).symm
    exact ⟨e,Nat.le_of_succ_le t,z⟩

theorem along (m : i ∈ cell x d j) (r : i ∈ cell x e k) (y : d ≤ e) :
    Seen (past x d) (cell x d j) j (cell x e k) k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le y
  clear y
  induction a generalizing d j with
  | zero =>
    have b := separate m r
    subst k;exact .self
  | succ a ih =>
    have v : d+1 ≤ depth x i.val := le_trans (by omega) r.1
    have u := layers p.own p.order d
    obtain ⟨l,b⟩ := (layers p.own p.order _).covers i v
    have t := u.part m b
    refine .child (k:=l) (u.coming m v).1 (by rw [← t];exact ⟨i,b⟩) ?_
    rw [← past_lower,← t]
    rw [show d+a.succ = d+1+a by omega] at r ⊢
    exact ih b r

variable (u : Slice x σ h a₀)
include u

omit p in
theorem Slice.local_eq (i : Fin n) : ∀ k ∈ fiber a₀ (a₀ i),
    Pile.Same (h k) (past x (σ i) k) := by
  intro k t
  rw [← u.uniform _ _ t]
  exact u.pile k

theorem Slice.key_cell :
    marked (row x n) h a₀ z ↔
    ∃ d ≥ σ z.2, IndexStack.wide z.2 (cell x d z.2) ∧
      z.1 = rows (row x n) (cell x d z.2) := by
  constructor
  · rintro ⟨L,r,v,m⟩
    obtain ⟨d,f,rfl⟩ := below p (r.change (u.local_eq _)) rfl (u.group _)
    exact ⟨d,f,v,m⟩
  rintro ⟨d,y,v,m⟩
  have b := v
  obtain ⟨_,_,h,_,_,_,_⟩ := b
  have w := ((layers p.own p.order _).tree _ ⟨_,h⟩).here
  have t := along p (u.at_site p z.2) w y
  rw [← u.group] at t
  exact ⟨_,t.change (fun k g => reverse_same (u.local_eq _ k g)),v,m⟩

end

/-! The paid directory is in exact bijection with all distinct wide keys of the history. -/
section

include p

variable {a₀ : Fin n → Fin n} {σ τ : Fin n → ℕ} {z : Key n}
variable {q b : ℕ}

def occurs (x : Cabinet F) (z : Key n) (d : ℕ) :=
  IndexStack.wide z.2 (cell x d z.2) ∧ z.1 = rows (row x n) (cell x d z.2)

def Slot (x : Cabinet F) (z : Key n) (q : ℕ) :=
  q < (directory x).1 ∧ ∃ (i : Fin n) (d : ℕ), Owns x i d ∧
    (directory x).2 q = record x i.val d ∧ stamp x i d = z

def beginAt (x : Cabinet F) (q : ℕ) := ((directory x).2 q).2.1
def endAt (x : Cabinet F) (q : ℕ) := ((directory x).2 q).2.2.1
def pivotOf (x : Cabinet F) (q : ℕ) := ((directory x).2 q).2.2.2

theorem occurs_at (a : occurs x z d) :
    ∃ i : Fin n, Owns x i d ∧ stamp x i d = z := by
  obtain ⟨i,t,m⟩ := owned p a.1
  obtain ⟨v,g⟩ := cell_at p m
  exact ⟨i,t,Prod.ext (by change rows _ (branch x i d) = _;rw [g];exact a.2.symm) v⟩

theorem occurs_of (y : big x i.val d = true) : occurs x (stamp x i d) d := by
  obtain ⟨w,m⟩ := (big_iff p).mp y
  rw [area p w] at m
  exact ⟨m,congrArg (rows (row x n)) (area p w)⟩

theorem Slot.unique (u : Slot x z q) (v : Slot x z b) : q = b := by
  obtain ⟨l,i,d,y,t,h⟩ := u
  obtain ⟨m,j,e,w,r,f⟩ := v
  exact slot_unique p (complete p).toListOK y w l m t r (h.trans f.symm)

omit p in
theorem Slot.single {z' : Key n} (u : Slot x z q) (v : Slot x z' q) : z = z' := by
  obtain ⟨_,i,d,y,t,rfl⟩ := u
  obtain ⟨_,j,e,w,r,rfl⟩ := v
  rw [t] at r
  obtain ⟨a,b⟩ := Prod.mk.inj r
  have eq : i = j := Fin.ext a
  rw [eq,(Prod.mk.inj b).1]

theorem to_slot (a : occurs x z d) :
    ∃ q, Slot x z q ∧ beginAt x q ≤ d ∧ d < endAt x q := by
  obtain ⟨i,h,t⟩ := occurs_at p a
  obtain ⟨q,m,r⟩ := (complete p).all i d h
  obtain ⟨_,e,f,o,_,w⟩ := exact_slot p (complete p).toListOK m r
  exact ⟨q,⟨m,i,e,o,f,w.trans t⟩,r.2⟩

theorem to_key (q : ℕ) (m : q < (directory x).1) : ∃ z : Key n, Slot x z q := by
  obtain ⟨i,d,w,r⟩ := (complete p).real q m
  exact ⟨_,m,i,d,w,r,rfl⟩

end

/-! Each directory interval determines precisely whether its address has been allocated at any intermediate stage. -/
section

include p

variable {a₀ : Fin n → Fin n} {σ τ : Fin n → ℕ} {z : Key n}
variable {q b : ℕ}

variable (u : Slot x z q)
include u

theorem Slot.nonempty : beginAt x q < endAt x q := by
  obtain ⟨_,i,d,o,r,_⟩ := u
  rw [beginAt,endAt,r]
  exact exit_gt p o.wide

theorem Slot.name : pivotOf x q = z.2.val := by
  obtain ⟨_,i,d,o,r,rfl⟩ := u
  rw [pivotOf,r]
  exact (head_eq p (big_depth p o.wide)).symm

theorem Slot.interval : occurs x z d ↔ beginAt x q ≤ d ∧ d < endAt x q := by
  constructor
  · intro v
    obtain ⟨b,l,t⟩ := to_slot p v
    rwa [u.unique p l]
  obtain ⟨_,i,e,o,r,rfl⟩ := u
  rw [beginAt,endAt,r]
  rintro ⟨a,b⟩
  obtain ⟨y,m⟩ := (run_iff p o.wide a).mp b
  rw [m]
  exact occurs_of p y

theorem Slot.first : occurs x z (beginAt x q) :=
  (u.interval p).mpr ⟨le_rfl,u.nonempty p⟩

theorem Slot.last : occurs x z (endAt x q - 1) := by
  have a := u.nonempty p
  exact (u.interval p).mpr ⟨by omega,by omega⟩

theorem Slot.remaining (s : Slice x σ h a₀) :
    marked (row x n) h a₀ z ↔ σ z.2 < endAt x q := by
  rw [s.key_cell p]
  constructor
  · rintro ⟨d,l,m⟩
    exact l.trans_lt ((u.interval p).mp m).2
  intro v
  exact ⟨_,Nat.le_sub_one_of_lt v,u.last p⟩

theorem Slot.present : marked (row x n) (piles n x) (currentPin n x) z :=
  (u.remaining p (slice_zero p)).mpr (Nat.zero_lt_of_lt (u.nonempty p))

end

end

/-! Relate the finite numeric output of the directory algorithm to every actual pair of the compressed terminal board. -/
section
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {x : Cabinet F}
  {h h' : Fin n → Pile F} {i j k l : Fin n} {d e q b : ℕ}
  {σ τ : Fin n → ℕ} {a₀ a₁ root : Fin n → Fin n} {z : Key n}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n} {f r : E}
variable (p : Sound n x)

section

include p

/-- An inverse map for proofs about named coordinates only. The program enumerates entries
by their integer indices and never inspects this map or constructs a key. -/
def codeFor (x : Cabinet F) (z : Key n) : ℕ :=
  if r : ∃ q, Slot x z q then r.choose else (directory x).1

theorem Slot.number (s : Slot x z q) : codeFor x z = q := by
  have h : ∃ a, Slot x z a := ⟨q,s⟩
  rw [codeFor,dite_eq_left h]
  exact Slot.unique p h.choose_spec s

theorem named (m : occurs x z d) : Slot x z (codeFor x z) := by
  obtain ⟨q,v,_⟩ := to_slot p m
  rwa [v.number p]

theorem slot_under (u : Slice x σ h a₀) (r : marked (row x n) h a₀ z) :
    Slot x z (codeFor x z) := by
  obtain ⟨d,_,m⟩ := (u.key_cell p).mp r
  exact named p (d:=d) m

theorem number_unique (u : Slice x σ h a₀) (v : Registry (row x n) h a₀ T D g) :
    Function.Injective (fun i => codeFor x (g i)) := by
  intro i k t
  have e := slot_under p u (v.valid i)
  rw [show codeFor x (g i) = codeFor x (g k) from t] at e
  exact v.unique (e.single (slot_under p u (v.valid k)))

theorem numbering (v : Registry (row x n) (piles n x) (currentPin n x) T D g) :
    ∃ a : Fin (directory x).1 ≃ E, ∀ i, Slot x (g (a i)) i.val := by
  let f : E → Fin (directory x).1 := fun i =>
    ⟨codeFor x (g i),(slot_under p (slice_zero p) (v.valid i)).1⟩
  have h : Function.Bijective f := by
    refine ⟨fun i j u => number_unique p (slice_zero p) v (congrArg Fin.val u),?_⟩
    intro j
    obtain ⟨z,r⟩ := to_key p j.val j.isLt
    obtain ⟨i,rfl⟩ := v.all _ (r.present p)
    exact ⟨i,Fin.ext (r.number p)⟩
  let e := Equiv.ofBijective f h
  refine ⟨e.symm,fun i => ?_⟩
  have eq : codeFor x (g (e.symm i)) = i.val := congrArg Fin.val (e.apply_symm_apply i)
  exact eq ▸ slot_under p (slice_zero p) (v.valid (e.symm i))

end

/-! Find the lowest wide run touching each axis. A scan compares start depths, and just one boundary query is needed for its last depth. -/
section

include p

def participates (x : Cabinet F) (y : Index) (i q : ℕ) :=
  !apart x i (y.2 q).2.2.2 (y.2 q).2.1

def lowSlot (x : Cabinet F) (y : Index) (i : ℕ) :=
  largest (participates x y i) (fun q => ((y.2 q).2.1:ℤ)) y.1

def pick (x : Cabinet F) (i : ℕ) := lowSlot x (directory x) i

def latest (x : Cabinet F) (y : Index) (i : ℕ) :=
  let q := lowSlot x y i
  if decide (q < y.1) && participates x y i q then
    min (y.2 q).2.2.1 (boundary x i (y.2 q).2.2.2)
  else 0

def extent (x : Cabinet F) (i : ℕ) := latest x (directory x) i

theorem occurs.pin (v : occurs x z d) : z.2 ∈ cell x d z.2 := by
  obtain ⟨i,_,w,_⟩ := v.1
  exact ((layers p.own p.order _).tree _ ⟨_,w⟩).here

theorem occurs.owner (v : occurs x z d) (w : i ∈ cell x d z.2) :
    big x i.val d = true ∧ stamp x i d = z := by
  obtain ⟨m,u⟩ := cell_at p w
  rw [big_iff p,stamp,u,m]
  exact ⟨⟨w.1,v.1⟩,Prod.ext v.2.symm rfl⟩

theorem Slot.eligible (t : Slot x z q) :
    participates x (directory x) i.val q = true ↔ i ∈ cell x (beginAt x q) z.2 := by
  change (!apart x i.val (pivotOf x q) (beginAt x q)) = true ↔ _
  rw [t.name p,Bool.not_eq_true',together p.own p.order]
  refine ⟨?_,fun u => ⟨_,u,(t.first p).pin p⟩⟩
  rintro ⟨a,u,b⟩
  rwa [← separate b ((t.first p).pin p)]

theorem Slot.join (t : Slot x z q) (v : occurs x z d) (w : i ∈ cell x d z.2) :
    participates x (directory x) i.val q = true :=
  (t.eligible p).mpr (lower_set p.own p.order ((t.first p).pin p) (v.pin p)
    ((t.interval p).mp v).1 w)

end

/-! At a positive endpoint, the selected slot supplies all lower-level tests inside the interval. -/
section

include p

def foundAt (x : Cabinet F) (i : ℕ) (q : ℕ) :=
  q < (directory x).1 ∧ participates x (directory x) i q = true

omit p in
theorem foundAt.best (t : foundAt x i.val q) :
    foundAt x i.val (pick x i.val) ∧ beginAt x q ≤ beginAt x (pick x i.val) := by
  have l := largest_bound (participates x (directory x) i.val)
    (fun b => (beginAt x b:ℤ)) (directory x).1
  have m := largest_spec (participates x (directory x) i.val)
    (fun b => (beginAt x b:ℤ)) _ q t.1 t.2
  exact ⟨⟨l.elim id (fun e => e.trans_lt (Nat.zero_lt_of_lt t.1)),m.1⟩,Int.ofNat_le.mp m.2⟩

theorem latest_hit (v : foundAt x i.val (pick x i.val)) :
    ∃ z : Key n, Slot x z (pick x i.val) ∧ i ∈ cell x (beginAt x (pick x i.val)) z.2 ∧
      extent x i.val = min (endAt x (pick x i.val)) (boundary x i.val z.2.val) := by
  obtain ⟨z,b⟩ := to_key p _ v.1
  refine ⟨z,b,(b.eligible p).mp v.2,?_⟩
  let q := pick x i.val
  change (if decide (q < (directory x).1) && participates x (directory x) i.val q then
    min (endAt x q) (boundary x i.val (pivotOf x q)) else 0) = _
  rw [b.name p,ite_eq_left (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true v.1,v.2⟩)]

theorem read_below (v : d < extent x i.val) :
    ∃ z : Key n, Slot x z (pick x i.val) ∧
      beginAt x (pick x i.val) < extent x i.val ∧
      (beginAt x (pick x i.val) ≤ d → occurs x z d ∧ i ∈ cell x d z.2) := by
  have r : foundAt x i.val (pick x i.val) := by
    by_contra w
    have e : extent x i.val = 0 := by
      unfold extent latest
      rw [show lowSlot x (directory x) i.val = pick x i.val from rfl]
      exact ite_eq_right (fun t => w (by simpa [foundAt] using t))
    omega
  obtain ⟨z,t,b,l⟩ := latest_hit p r
  refine ⟨z,t,?_,fun m => ?_⟩
  · rw [l,lt_min_iff]
    exact ⟨t.nonempty p,(cell_iff p.own p.order b).mp ((t.first p).pin p)⟩
  rw [l,lt_min_iff] at v
  have u := (t.interval p).mpr ⟨m,v.1⟩
  obtain ⟨k,y,h⟩ := (common_iff p.own p.order).mpr v.2
  exact ⟨u,by rwa [← separate h (u.pin p)]⟩

end

/-! A numeric cut-off records exactly all the wide cells on an axis, including the case of an empty directory. -/
section

include p

theorem Slot.agree_at {z' : Key n} (a : Slot x z q) (b : Slot x z' e)
    (u : occurs x z d) (v : occurs x z' d)
    (s : i ∈ cell x d z.2) (t : i ∈ cell x d z'.2) : q = e := by
  have g := (u.owner p s).2.symm.trans (v.owner p t).2
  subst z'
  exact a.unique p b

theorem wide_before (h : d < extent x i.val) : big x i.val d = true := by
  obtain ⟨z,t,_,m⟩ := read_below p h
  rcases le_total (beginAt x (pick x i.val)) d with l|l
  · exact ((m l).1.owner p (m l).2).1
  have b := h
  have y := read_below (i:=i) (d:=beginAt x (pick x i.val)) p
  obtain ⟨_,_,v,_⟩ := read_below p b
  obtain ⟨z,_,_,r⟩ := y v
  exact big_early p ((r le_rfl).1.owner p (r le_rfl).2).1 l

theorem before_wide (v : big x i.val d = true) :
    d < extent x i.val ∧ (beginAt x (pick x i.val) ≤ d →
      Slot x (stamp x i d) (pick x i.val)) := by
  let z := stamp x i d
  have t := occurs_of p v
  obtain ⟨q,a,_,w⟩ := to_slot p t
  have m : i ∈ cell x d z.2 := location p (big_depth p v)
  have j : foundAt x i.val q := ⟨a.1,a.join p t m⟩
  obtain ⟨b,f⟩ := j.best
  obtain ⟨z',l,r,c⟩ := latest_hit p b
  rw [c,lt_min_iff]
  rcases lt_or_ge d (beginAt x (pick x i.val)) with y|y
  · exact ⟨⟨y.trans (l.nonempty p),y.trans ((cell_iff p.own p.order r).mp ((l.first p).pin p))⟩,
      fun m => (y.not_ge m).elim⟩
  have v₀ := (a.interval p).mpr ⟨f,y.trans_lt w⟩
  have g : i ∈ cell x (beginAt x (pick x i.val)) z.2 :=
    lower_set p.own p.order (v₀.pin p) (t.pin p) y m
  have e := a.agree_at p l v₀ (l.first p) g r
  rw [← e] at l ⊢
  have b := a.single l
  subst z'
  exact ⟨⟨w,(cell_iff p.own p.order m).mp (t.pin p)⟩,fun _ => a⟩

theorem extent_iff : d < extent x i.val ↔ big x i.val d = true :=
  ⟨wide_before p,fun a => (before_wide p a).1⟩

end

end

end NR53.Phys.Bands.Level

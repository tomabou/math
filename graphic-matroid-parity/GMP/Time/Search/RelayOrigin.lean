import GMP.Time.Search.HubInitial
import GMP.Time.Search.Priority

/-!
# A positive scalar key for one ordered HI position
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

abbrev Stamp := ℕ ×ₗ ℕ
def atTime (d x : ℕ) : Stamp := toLex (d,x)
def height (b x : ℕ) := (x-1)/b
def ordinal (b x : ℕ) := (x-1)%b
def day (b x y : ℕ) := height b x + height b y
def due (b x y : ℕ) := atTime (day b x y) x
def name (b : ℕ) (p : Position) := b*Position.level p+Position.slot p+1
def get (b x : ℕ) := Position.atSlot (height b x) (ordinal b x)

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

theorem atTime_le : atTime d x ≤ atTime c y ↔ d < c ∨ d = c ∧ x ≤ y :=
  Prod.Lex.toLex_le_toLex

theorem atTime_lt : atTime d x < atTime c y ↔ d < c ∨ d = c ∧ x < y :=
  Prod.Lex.toLex_lt_toLex

theorem time_same : atTime d x = atTime c y ↔ d = c ∧ x = y := by
  simp [atTime]

theorem height_mono (b : ℕ) : Monotone (height b) :=
  fun _ _ h => Nat.div_le_div_right (Nat.sub_le_sub_right h 1)

theorem height_name {p : Position} (w : Position.slot p < b) :
    height b (name b p) = Position.level p := by
  rw [height,name,Nat.add_sub_cancel,Nat.add_comm,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt w),Nat.div_eq_of_lt w,zero_add]

theorem ordinal_name {p : Position} (w : Position.slot p < b) :
    ordinal b (name b p) = Position.slot p := by
  rw [ordinal,name,Nat.add_sub_cancel,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt w]

theorem name_get (b : ℕ) (h : x ≠ 0) : name b (get b x) = x := by
  simp only [name,get,Position.level_slot,Position.slot_slot,height,ordinal,
    Nat.div_add_mod]
  omega

theorem get_name {p : Position} (w : Position.slot p < b) : get b (name b p) = p := by
  rw [get,height_name w,ordinal_name w]
  rfl

theorem name_le {p q : Position} (w : Position.slot p < b) (s : Position.slot q < b) :
    name b p ≤ name b q ↔ p ≤ q := by
  rw [name,name,Position.le_iff]
  rcases lt_trichotomy (Position.level p) (Position.level q) with h|h|h
  · have m := Nat.mul_le_mul_left b h
    rw [Nat.mul_succ] at m
    omega
  · rw [h]
    omega
  have m := Nat.mul_le_mul_left b h
  rw [Nat.mul_succ] at m
  omega

theorem get_le (w : 0 < b) (s : x ≠ 0) (r : y ≠ 0) : get b x ≤ get b y ↔ x ≤ y := by
  rw [← name_le (b:=b) (p:=get b x) (q:=get b y) (Nat.mod_lt _ w) (Nat.mod_lt _ w),
    name_get b s,name_get b r]

theorem due_left (b y : ℕ) : StrictMono (fun x => due b x y) := by
  intro x z h
  have t := height_mono b h.le
  exact atTime_lt.mpr (by unfold day; omega)

theorem due_right (b x : ℕ) : Monotone (due b x) := by
  intro y z h
  have t := height_mono b h
  exact atTime_le.mpr (by unfold day; omega)

end GMP.Search.Relay

/-!
# Sound marks and chronological obligations of a prefix
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

def Reached (D : System) (S : Links) (i x : ℕ) := ∃ j, S j x ∧ D.reaches j i
def Suffix (D : System) (T : Links) (j y : ℕ) := ∃ k, T k y ∧ D.reaches j k
def Connects (D : System) (S T : Links) (x y : ℕ) := ∃ j, Reached D S j x ∧ Suffix D T j y

def Before (P m : Sparse) (b i j : ℕ) := due b (P.value i) (m.value j)
def HighSide (b x y : ℕ) := height b y < height b x

structure Event (D : System) (P m : Sparse) (b i j : ℕ) : Prop where
  edge : D.link i j
  high : P.value i ≠ 0
  low : m.value j ≠ 0
  side : HighSide b (P.value i) (m.value j)

def Pending (D : System) (P m : Sparse) (b : ℕ) (τ : Stamp) (i j : ℕ) :=
  Event D P m b i j ∧ τ < Before P m b i j

structure High (D : System) (S : Links) (P m : Sparse) (b : ℕ) (τ : Stamp) : Prop where
  size : P.size = D.count
  legal : ∀ ⦃i⦄, P.value i ≠ 0 → D.on i ∧ Reached D S i (P.value i)
  start : ∀ ⦃i x⦄, S i x → P.value i = x ∧ x ≠ 0
  closed : ∀ ⦃i x j⦄, S i x → ¬ D.link j i
  written : ∀ ⦃i⦄, P.value i ≠ 0 → S i (P.value i) ∨
    m.value i ≠ 0 ∧ Before P m b i i ≤ τ

structure Processed (D : System) (P m : Sparse) (b : ℕ) (τ : Stamp) (J : Links) : Prop where
  done : ∀ ⦃i j⦄, Event D P m b i j → Before P m b i j ≤ τ →
    Earlier (P.value j) (P.value i) ∧ J (P.value i) (m.value j)

structure State (D : System) (S T : Links) (P m : Sparse) (b : ℕ) (τ : Stamp) (J : Links) : Prop where
  low : Low D T m
  high : High D S P m b τ
  history : Processed D P m b τ J
  reports : ∀ ⦃x y⦄, J x y → Connects D S T x y

theorem Event.connects (e : Event D P m b i j) (h : High D S P m b τ) (l : Low D T m) :
    Connects D S T (P.value i) (m.value j) := by
  obtain ⟨_,u,t,r⟩ := h.legal e.high
  exact ⟨j,⟨u,t,r.tail e.edge⟩,(l.legal e.low).2⟩

theorem Reached.next (p : Reached D S i x) (e : D.link i j) : Reached D S j x := by
  obtain ⟨u,h,r⟩ := p
  exact ⟨u,h,r.tail e⟩

theorem Suffix.prev (p : Suffix D T j y) (e : D.link i j) : Suffix D T i y := by
  obtain ⟨u,h,r⟩ := p
  exact ⟨u,h,r.head e⟩

theorem Suffix.low (p : Suffix D T j y) (h : Low D T m) : Earlier (m.value j) y := by
  obtain ⟨u,t,r⟩ := p
  exact h.least r t

theorem State.empty (dim : Dimensions) (b : ℕ) (τ : Stamp) :
    State (System.blank dim) Hub.none Hub.none (fresh (System.blank dim).count)
      (fresh (System.blank dim).count) b τ Hub.none := by
  refine ⟨low_empty _,⟨rfl,?_,?_,?_,?_⟩,⟨?_⟩,?_⟩
  · exact fun _ h => (h rfl).elim
  · exact fun _ _ h => False.elim h
  · exact fun _ _ _ h => False.elim h
  · exact fun _ h => (h rfl).elim
  · exact fun _ _ h => False.elim h.edge
  exact fun _ _ h => False.elim h

end GMP.Search.Relay

/-!
# The path of every first required contact is served
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

def Lowest (D : System) (S : Links) (i x : ℕ) := ∀ z, Reached D S i z → x ≤ z
def Earliest (D : System) (T : Links) (j y : ℕ) := ∀ z, Suffix D T j z → y ≤ z

theorem State.route (s : State D S T P m b τ J)
    (r : S i x) (p : D.reaches i j) (u : Suffix D T j y) (best : Lowest D S j x)
    (side : HighSide b x y) (time : due b x y ≤ τ) : P.value j = x ∧ x ≠ 0 := by
  induction p with
  | refl => exact s.high.start r
  | @tail a z p e ih =>
    obtain ⟨a₁,x₁⟩ := ih (u.prev e) (fun _ q => best _ (q.next e))
    obtain ⟨n,k⟩ := u.low s.low
    have event : Event D P m b a z :=
      ⟨e,by rwa [a₁],n,by rw [a₁]; exact (height_mono _ k).trans_lt side⟩
    have l : Before P m b a z ≤ τ := by
      rw [Before,a₁]
      exact (due_right b x k).trans time
    obtain ⟨m₁,m₂⟩ := (s.history.done event l).1
    exact ⟨le_antisymm (m₂.trans_eq a₁) (best _ (s.high.legal m₁).2),x₁⟩

theorem State.boundary (s : State D S T P m b τ J) (p : Reached D S i x) (e : D.link i j)
    (r : Suffix D T j y) (best : Lowest D S i x) (last : Earliest D T j y)
    (side : HighSide b x y) (time : due b x y ≤ τ) : J x y := by
  obtain ⟨a,v,k⟩ := p
  obtain ⟨x₁,x₂⟩ := s.route v k (r.prev e) best side time
  obtain ⟨y₁,y₂⟩ := r.low s.low
  have m₁ := le_antisymm y₂ (last _ (s.low.legal y₁).2)
  have h : Event D P m b i j := ⟨e,by rwa [x₁],y₁,by rwa [x₁,m₁]⟩
  have out := (s.history.done h (by rwa [Before,x₁,m₁])).2
  rwa [x₁,m₁] at out

def Switch (D : System) (S T : Links) (x y : ℕ) :=
  ∀ i, Reached D S i x → Suffix D T i y → Lowest D S i x ∨ Earliest D T i y

theorem State.issued (s : State D S T P m b τ J) (p : S i x) (r : T j y)
    (path : D.reaches i j) (switch : Switch D S T x y) (dif : ¬ T i y)
    (last : Earliest D T j y) (side : HighSide b x y) (time : due b x y ≤ τ) : J x y := by
  have suff : Suffix D T j y := ⟨_,r,.refl⟩
  have ne : i ≠ j := fun e => dif (e.symm ▸ r)
  clear r dif
  induction path with
  | refl => exact False.elim (ne rfl)
  | @tail a z path e ih =>
    have q : Reached D S a x := ⟨_,p,path⟩
    rcases switch _ q (suff.prev e) with u | v
    · exact s.boundary q e suff u last side time
    by_cases k : i = a
    · subst a
      apply s.boundary q e suff _ last side time
      rintro u ⟨v,h,l⟩
      cases l with
      | refl => exact ((s.high.start p).1.symm.trans (s.high.start h).1).le
      | tail _ a => exact (s.high.closed p a).elim
    exact ih v (suff.prev e) k

end GMP.Search.Relay

/-!
# The scalar biclique switch is witnessed by physical contacts
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

structure Ends (D : System) (S T : Links) : Prop where
  unique : ∀ ⦃i x y⦄, T i x → T i y → x = y
  last : ∀ ⦃i x j⦄, T i x → ¬ D.link i j
  apart : ∀ ⦃i x y⦄, S i x → ¬ T i y

variable {B : Type*} {A : Contacts B}

theorem Ends.least (q : Ends D S T) (s : T j y) : Earliest D T j y := by
  rintro z ⟨k,h,p⟩
  rcases _root_.Relation.ReflTransGen.cases_head p with e | ⟨_,v,_⟩
  · subst k
    exact (q.unique s h).le
  exact (q.last s v).elim

theorem State.switch (s : State D S T P m b τ J) (w : 0 < b)
    (phys : ∀ ⦃u v⦄, Connects D S T u v → A.edge (get b u) (get b v))
    (f : A.First (get b x) (get b y)) : Switch D S T x y := by
  intro i x₁ y₁
  let X := fun a => ∃ z, Reached D S i z ∧ get b z = a
  let Y := fun a => ∃ z, Suffix D T i z ∧ get b z = a
  have full : ∀ {a d}, X a → Y d → A.edge a d := by
    rintro _ _ ⟨u,p,rfl⟩ ⟨v,t,rfl⟩
    exact phys ⟨i,p,t⟩
  have nonzero : ∀ ⦃z⦄, Reached D S i z → z ≠ 0 :=
    fun _ z => (s.high.start z.choose_spec.1).2
  have nonzero' : ∀ ⦃z⦄, Suffix D T i z → z ≠ 0 := fun _ z =>
    (Nat.pos_of_ne_zero (z.low s.low).1).trans_le (z.low s.low).2 |>.ne'
  rcases f.biclique (X:=X) (Y:=Y) ⟨_,x₁,rfl⟩ ⟨_,y₁,rfl⟩ full with l | r
  · exact .inl fun _ h => (get_le w (nonzero x₁) (nonzero h)).mp (l _ ⟨_,h,rfl⟩)
  exact .inr fun _ h => (get_le w (nonzero' y₁) (nonzero' h)).mp (r _ ⟨_,h,rfl⟩)

theorem State.first (s : State D S T P m b τ J) (e : Ends D S T) (w : 0 < b)
    (phys : ∀ ⦃u v⦄, Connects D S T u v → A.edge (get b u) (get b v))
    (f : A.First (get b x) (get b y)) (h : Connects D S T x y)
    (side : HighSide b x y) (time : due b x y ≤ τ) : J x y := by
  obtain ⟨_,⟨_,u,p⟩,_,v,q⟩ := h
  exact s.issued u v (p.trans q) (s.switch w phys f) (e.apart u) (e.least v) side time

end GMP.Search.Relay


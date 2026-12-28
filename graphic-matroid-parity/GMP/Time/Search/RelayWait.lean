import GMP.Time.Search.RelayDelta

/-!
# A common ledger for arrival batches and activation batches
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

def Active (P m : Sparse) (b i j : ℕ) :=
  P.value i ≠ 0 ∧ m.value j ≠ 0 ∧ HighSide b (P.value i) (m.value j)

def Added (K : Links) (P m : Sparse) (b : ℕ) : Links :=
  fun i j => K i j ∧ Active P m b i j

theorem Event.active (e : Event D P m b i j) : Active P m b i j :=
  ⟨e.high,e.low,e.side⟩

theorem of_active (e : D.link i j) (h : Active P m b i j) : Event D P m b i j :=
  ⟨e,h.1,h.2.1,h.2.2⟩

structure Adds (D D' : System) (P m P' m' : Sparse) (b : ℕ) (τ : Stamp) (K : Links) : Prop where
  old : ∀ ⦃i j⦄, Event D P m b i j → Event D' P' m' b i j ∧
    P'.value i = P.value i ∧ m'.value j = m.value j
  new : ∀ ⦃i j⦄, Added K P' m' b i j → Pending D' P' m' b τ i j
  all : ∀ ⦃i j⦄, Event D' P' m' b i j → Event D P m b i j ∨ K i j
  stays : ∀ ⦃i⦄, P.value i ≠ 0 → P'.value i = P.value i

variable {K : Links}

theorem Adds.pending (a : Adds D D' P m P' m' b τ K) (i j : ℕ) :
    Pending D' P' m' b τ i j ↔ Pending D P m b τ i j ∨ Added K P' m' b i j := by
  constructor
  · rintro ⟨e,n⟩
    rcases a.all e with old | k
    · obtain ⟨_,p,q⟩ := a.old old
      rw [Before,p,q] at n
      exact .inl ⟨old,n⟩
    exact .inr ⟨k,e.active⟩
  rintro (⟨e,t⟩|k)
  · obtain ⟨v,p,q⟩ := a.old e
    exact ⟨v,by rwa [Before,p,q]⟩
  exact a.new k

theorem Adds.processed (a : Adds D D' P m P' m' b τ K) (h : Processed D P m b τ J) :
    Processed D' P' m' b τ J := by
  constructor
  intro i j e z
  rcases a.all e with old | k
  · obtain ⟨_,p,q⟩ := a.old old
    rw [Before,p,q] at z
    have w := h.done old z
    rwa [p,q,a.stays w.1.1]
  exact False.elim ((a.new ⟨k,e.active⟩).2.not_ge z)

theorem Reached.mono (r : Reached D S i x) (e : D.Grows D' c L)
    (h : ∀ i x, S i x → S' i x) : Reached D' S' i x := by
  obtain ⟨j,u,q⟩ := r
  exact ⟨j,h _ _ u,prior_route e q⟩

theorem Connects.mono (r : Connects D S T x y) (e : D.Grows D' c L)
    (h : ∀ i x, S i x → S' i x) : Connects D' S' T x y := by
  obtain ⟨j,u,k,t,q⟩ := r
  exact ⟨j,u.mono e h,k,t,prior_route e q⟩

end GMP.Search.Relay

/-!
# An activation reserves every newly due incoming arc
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

abbrev Change (D : System) (W : Web) (r y : ℕ) (m m' : Sparse) (q : Edges) (z : Array ℕ) :=
  Wave D.count W.back (fun _ => true) y m #[(D.count,r)] m' q z

def Incoming (a : Edges) : Links := fun i j => (j,i) ∈ a

structure Activation (D : System) (T : Links) (b : ℕ) (τ : Stamp) (r y : ℕ) : Prop where
  active : D.on r
  pos : 0 < y
  last : Last T y
  timely : ∀ x, HighSide b x y → τ < due b x y

theorem activated (v : D.Safe c) (w : Stored W D) (h : State D S T P m b τ J)
    (a : Activation D T b τ r y) (p : Change D W r y m m' q z) :
    Low D (Extend T r y) m' :=
  h.low.activate v w.reverse a.last a.active p

theorem activation_adds (v : D.Safe c) (w : Stored W D) (h : State D S T P m b τ J)
    (a : Activation D T b τ r y) (p : Change D W r y m m' q z) :
    Adds D D P m P m' b τ (Incoming q) := by
  refine ⟨?_,?_,?_,fun _ _ => rfl⟩
  · intro i j e
    have l := p.keep e.low
    exact ⟨⟨e.edge,e.high,p.persistence e.low,by rw [l]; exact e.side⟩,rfl,l⟩
  · rintro i j ⟨s,o,k,d⟩
    rcases (p.tasks (j,i)).mp s with t | ⟨g,f⟩
    · have e : (j,i) = (D.count,r) := by simpa using t
      have l := v.on_bound (activated v w h a p |>.legal k).1
      exact False.elim (l.ne (congrArg Prod.fst e))
    have m₁ := (p.label g).2.1
    refine ⟨⟨(w.reverse _ _).mp f,o,k,d⟩,?_⟩
    rw [Before,m₁]
    exact a.timely _ (m₁ ▸ d)
  intro i j e
  rcases p.marks j with l | g
  · exact .inl ⟨e.edge,e.high,l ▸ e.low,l ▸ e.side⟩
  exact .inr ((p.tasks (j,i)).mpr (.inr ⟨g.1,(w.reverse _ _).mpr e.edge⟩))

theorem activation_state (v : D.Safe c) (w : Stored W D) (h : State D S T P m b τ J)
    (a : Activation D T b τ r y) (p : Change D W r y m m' q z) :
    State D S (Extend T r y) P m' b τ J := by
  refine ⟨activated v w h a p,{h.high with written := ?_},
    (activation_adds v w h a p).processed h.history,?_⟩
  · intro i k
    rcases h.high.written k with l | ⟨e,t⟩
    · exact .inl l
    exact .inr ⟨p.persistence e,by rwa [Before,p.keep e]⟩
  intro x y t
  obtain ⟨i,w,j,g,l⟩ := h.reports t
  exact ⟨i,w,j,.inl g,l⟩

end GMP.Search.Relay

/-!
# Installing a new source at its terminal address
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

def extend (S : Links) (r x : ℕ) : Links := fun i y => S i y ∨ x ≠ 0 ∧ i = r ∧ y = x

def put (P : Sparse) (r x : ℕ) := if x = 0 then P else update P r x

structure Insertion (D D' : System) (S T : Links) (b : ℕ) (τ : Stamp) (r x : ℕ) : Prop where
  young : x ≠ 0 → D'.on r ∧ ¬ D.on r
  root : ∀ ⦃i y j⦄, extend S r x i y → ¬ D'.link j i
  timely : x ≠ 0 → ∀ y, Suffix D' T r y → HighSide b x y → τ < due b x y

theorem extend_more (S : Links) (r x : ℕ) : ∀ i y, S i y → extend S r x i y :=
  fun _ _ t => .inl t

theorem Insertion.bound (a : Insertion D D' S T b τ r x) (e : D.Grows D' c L)
    (h : High D S P m b τ) (p : x ≠ 0) : r < P.size := by
  have k : P.size = D'.count := by rw [h.size,System.count,System.count,e.same]
  exact k ▸ e.after.on_bound (a.young p).1

theorem Insertion.older (a : Insertion D D' S T b τ r x) (e : D.Grows D' c L)
    (h : High D S P m b τ) (p : D.on i) : (put P r x).value i = P.value i := by
  unfold put
  split
  · rfl
  next v => exact update_other (a.bound e h v) _ (fun t => (a.young v).2 (t.symm ▸ p))

theorem Insertion.label (a : Insertion D D' S T b τ r x) (e : D.Grows D' c L)
    (h : High D S P m b τ) (k : (put P r x).value i ≠ 0) :
    P.value i ≠ 0 ∧ (put P r x).value i = P.value i ∨
      x ≠ 0 ∧ i = r ∧ (put P r x).value i = x := by
  by_cases p : x = 0
  · simp only [put,p,ite_true] at k ⊢
    exact .inl ⟨k,trivial⟩
  by_cases p' : r = i
  · subst i
    exact .inr ⟨p,rfl,by rw [put,ite_eq_right p,update_at (a.bound e h p)]⟩
  have v : (put P r x).value i = P.value i := by
    rw [put,ite_eq_right p,update_other (a.bound e h p) _ p']
  exact .inl ⟨v ▸ k,v⟩

theorem Insertion.high (a : Insertion D D' S T b τ r x) (e : D.Grows D' c L)
    (h : High D S P m b τ) (f : Painting D D' T m m') :
    High D' (extend S r x) (put P r x) m' b τ := by
  refine ⟨?_,?_,?_,a.root,?_⟩
  · unfold put
    split <;> simp only [update_size,h.size,System.count,e.same]
  · intro i t
    rcases a.label e h t with ⟨p,k⟩ | ⟨p,rfl,k⟩
    · obtain ⟨u,q⟩ := h.legal p
      rw [k]
      exact ⟨(e.old u).1,q.mono e (extend_more S r x)⟩
    exact ⟨(a.young p).1,_,.inr ⟨p,rfl,k⟩,.refl⟩
  · rintro i y (v|⟨p,rfl,rfl⟩)
    · obtain ⟨k,t⟩ := h.start v
      rw [a.older e h (h.legal (i:=i) (by rwa [k])).1]
      exact ⟨k,t⟩
    exact ⟨by rw [put,ite_eq_right p,update_at (a.bound e h p)],p⟩
  intro i t
  rcases a.label e h t with ⟨p,k⟩ | ⟨p,rfl,k⟩
  · rw [Before,k,f.prior (h.legal p).1]
    exact (h.written p).imp_left Or.inl
  exact .inl (.inr ⟨p,rfl,k⟩)

end GMP.Search.Relay

/-!
# Events introduced by an arrival have its high key
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

theorem Insertion.unseen (a : Insertion D D' S T b τ r x) (e : D.Grows D' c L)
    (h : State D S T P m b τ J) (f : Painting D D' T m m')
    (t : Added L (put P r x) m' b i j) :
    x ≠ 0 ∧ i = r ∧ (put P r x).value i = x := by
  refine (a.label e h.high t.2.1).resolve_left ?_
  exact fun p => f.terminal e h.low t.1 t.2.2.1 (h.high.legal p.1).1

theorem Insertion.adds (a : Insertion D D' S T b τ r x) (e : D.Grows D' c L)
    (h : State D S T P m b τ J) (f : Painting D D' T m m') :
    Adds D D' P m (put P r x) m' b τ L := by
  refine ⟨?_,?_,?_,fun _ t => a.older e h.high (h.high.legal t).1⟩
  · intro i j s
    obtain ⟨u,v⟩ := e.before.ends s.edge
    have k := a.older e h.high u
    have l := f.prior v
    exact ⟨⟨(e.links _ _).mpr (.inl s.edge),by rw [k]; exact s.high,by rw [l]; exact s.low,
      by rw [k,l]; exact s.side⟩,k,l⟩
  · intro i j t
    refine ⟨of_active (new_edge e t.1) t.2,?_⟩
    obtain ⟨p,rfl,k⟩ := a.unseen e h f t
    rw [Before,k]
    apply a.timely p
    · exact Suffix.prev (D:=D') (T:=T) (f.legal t.2.2.1).2 (new_edge e t.1)
    rw [← k]
    exact t.2.2.2
  intro i j t
  rcases (e.links _ _).mp t.edge with u | v
  · obtain ⟨y,z⟩ := e.before.ends u
    have k := a.older e h.high y
    have l := f.prior z
    have r := t.active
    rw [Active,k,l] at r
    exact .inl (of_active u r)
  exact .inr v

theorem Insertion.enter (a : Insertion D D' S T b τ r x) (e : D.Grows D' c L)
    (h : State D S T P m b τ J) (k : Low D' T m') (f : Painting D D' T m m') :
    State D' (extend S r x) T (put P r x) m' b τ J :=
  ⟨k,a.high e h.high f,(a.adds e h f).processed h.history,
    fun _ _ t => (h.reports t).mono e (extend_more S r x)⟩

theorem Insertion.credit (a : Insertion D D' S T b τ r x) (e : D.Grows D' c L)
    (h : High D S P m b τ) (W : Web) (u : Sparse) :
    Web.funds D'.count W (put P r x) u ≤ Web.funds D'.count W P u := by
  by_cases p : x = 0
  · rw [put,ite_eq_left p]
  have q : P.value r = 0 := by_contra fun t => (a.young p).2 (h.legal t).1
  have z : P.size = D'.count := by rw [h.size,System.count,System.count,e.same]
  have c := credit_paid (e.after.on_bound (a.young p).1) z q (Nat.pos_of_ne_zero p) W.front
  rw [put,ite_eq_right p,Web.funds,Web.funds]
  omega

end GMP.Search.Relay

/-!
# The cursor may cross an empty interval
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

def Gap (D : System) (P m : Sparse) (b : ℕ) (τ σ : Stamp) :=
  ∀ ⦃i j⦄, Pending D P m b τ i j → σ < Before P m b i j

theorem Gap.advance (g : Gap D P m b τ σ) (c : τ ≤ σ) (h : State D S T P m b τ J) :
    State D S T P m b σ J := by
  refine ⟨h.low,{h.high with written := ?_},⟨?_⟩,h.reports⟩
  · exact fun _ w => (h.high.written w).imp_right (fun p => ⟨p.1,p.2.trans c⟩)
  intro i j e w
  exact h.history.done e (le_of_not_gt fun k => w.not_gt (g ⟨e,k⟩))

theorem Gap.pending (g : Gap D P m b τ σ) (c : τ ≤ σ) :
    Pending D P m b σ = Pending D P m b τ := by
  funext i j
  exact propext ⟨fun p => ⟨p.1,c.trans_lt p.2⟩,fun p => ⟨p.1,g p⟩⟩

theorem order_coincides (b x y : ℕ) :
    due b x y = atTime d x ↔ day b x y = d := by
  rw [due,time_same,and_iff_left rfl]

theorem above (p : HighSide b x y) : day b x y < 2*height b x := by
  unfold HighSide at p
  unfold day
  omega

theorem ahead (p : HighSide b x y) : 2*height b y < day b x y := by
  unfold HighSide at p
  unfold day
  omega

end GMP.Search.Relay


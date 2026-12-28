import GMP.Time.Search.CityVisit

/-!
# One array of directory references with exact ghost histories
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

structure State where
  office : ℕ → Office
  store : Directory

abbrev State.atSite (Z : State) (i : ℕ) := (Z.office i).z.site

def State.install (Z : State) (i : ℕ) (b : Office) : State :=
  ⟨Function.update Z.office i b,Z.store.setIfInBounds i b.z.pocket⟩

def Arcs (a : Station) (Z : State) : Relation :=
  fun p q => ∃ i ≤ a.K, direct (Z.office i).z (Z.office i).E p q

def Printed (a : Station) (Z : State) (L : List Ticket) :=
  ∀ i j, line i j L = if i ≤ a.K then cards (Z.office i).z j else []

def reserves (a : Station) (Z : State) :=
  ∑ i ∈ Finset.range (a.K+1), Depot.credit a.g (Z.office i).z

def bill (a : Station) (Z : State) (x : Tickets) (y : Batch) :=
  reserves a Z+x.size+y.size

structure Stable (a : Station) (Z : State) : Prop where
  width : Z.store.size = a.K+1
  good : ∀ i ≤ a.K, Good a i (Z.office i)
  data : ∀ i ≤ a.K, Z.store[i]? = some (Z.office i).z.pocket

variable {Z : State}

theorem State.install_here (Z : State) (i : ℕ) (b : Office) :
    (Z.install i b).office i = b := by simp [install]

theorem State.install_other (Z : State) (b : Office) (q : j ≠ i) :
    (Z.install i b).office j = Z.office j := Function.update_of_ne q _ _

theorem Stable.install (w : Stable a Z) (r : i ≤ a.K) (k : Good a i b) :
    Stable a (Z.install i b) := by
  refine ⟨(Array.size_setIfInBounds ..).trans w.width,?_,?_⟩
  · intro j ok
    by_cases y : j = i
    · subst j
      rwa [State.install_here]
    rw [State.install_other _ _ y]
    exact w.good _ ok
  intro j ok
  change (Z.store.setIfInBounds i b.z.pocket)[j]? = _
  rw [Array.getElem?_setIfInBounds]
  by_cases y : j = i
  · subst j
    rw [State.install_here,w.width,ite_eq_left rfl,ite_eq_left (Nat.lt_succ_of_le r)]
  rw [ite_eq_right (Ne.symm y),State.install_other _ _ y]
  exact w.data _ ok

theorem credit_install (r : i ≤ a.K) (Z : State) (b : Office) :
    reserves a (Z.install i b) + Depot.credit a.g (Z.office i).z =
      reserves a Z + Depot.credit a.g b.z := by
  have h : i ∈ Finset.range (a.K+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le r)
  unfold reserves
  rw [← Finset.sum_erase_add _ _ h,← Finset.sum_erase_add (Finset.range _) (fun j =>
    Depot.credit a.g (Z.office j).z) h,State.install_here]
  have e := Finset.sum_congr (s₁:=(Finset.range (a.K+1)).erase i) rfl
    (f:=fun j => Depot.credit a.g ((Z.install i b).office j).z)
    (g:=fun j => Depot.credit a.g (Z.office j).z)
    (fun j hj => by rw [State.install_other _ _ (Finset.mem_erase.mp hj).1])
  rw [e]
  omega

end GMP.Search.City

/-!
# Global ownership of each miniature ticket and arc
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

theorem Printed.atSite (p : Printed a Z l) (m : Good a i (Z.office i)) (s : i ≤ a.K) :
    Present (Z.office i).z l := by
  intro j
  rw [m.site,p,ite_eq_left s]

theorem Printed.install (p : Printed a Z (l ++ x.toList))
    (s : i ≤ a.K) (m : Good a i (Z.office i)) (w : Admission a i u (Z.office i) x y b x' y') :
    Printed a (Z.install i b) (l ++ x'.toList) := by
  intro j k
  by_cases d : j = i
  · subst j
    have h := w.log.prior l (p.atSite m s) k
    rw [w.good.site] at h
    rwa [State.install_here,ite_eq_left s]
  rw [State.install_other _ _ d,← p,line_append,line_append,
    w.log.others j k (by rw [m.site]; exact Ne.symm d)]

def OnDay (a : Station) (u : Signal) (Z : State) (p : Pin) :=
  p = u.pin ∨ ∃ i ≤ a.K, Dawn (Z.atSite i) u.time p

def Graph (a : Station) (u : Signal) (Z Z' : State) (y y' : Batch) :=
  ∃ R, Added y y' R ∧ (∀ p q, Arcs a Z' p q ↔ Arcs a Z p q ∨ R p q) ∧
    ∀ p q, R p q → OnDay a u Z' p ∨ OnDay a u Z' q

structure Transition (a : Station) (u : Signal)
    (Z : State) (x : Tickets) (y : Batch) (Z' : State) (x' : Tickets) (y' : Batch) : Prop where
  extend : ∀ i ≤ a.K, (Z.atSite i).Prefix (Z'.atSite i)
  newRow : ∀ i ≤ a.K, ∀ j, (Z.atSite i).created (Z'.atSite i) j →
    (Z'.atSite i).tree.birth j = u.time
  grow : x.toList <+: x'.toList
  tickets : ∀ l, Printed a Z (l ++ x.toList) → Printed a Z' (l ++ x'.toList)
  arcs : Graph a u Z Z' y y'

theorem Stable.skip (h : Stable a Z) (u : Signal) (x : Tickets) (y : Batch) :
    Transition a u Z x y Z x y :=
  ⟨fun i d => Frame.same (h.good i d).wired.good.tiling.proper,
    fun _ _ _ t => (t.2 t.1).elim,List.prefix_refl _,fun _ => id,fun _ _ => False,
    ⟨[],by simp,⟨(fun _ h => nomatch h),fun _ _ h => h.elim⟩⟩,
    fun _ _ => by simp,fun _ _ h => h.elim⟩

theorem Transition.day (h : Transition a u Z x y Z' x' y')
    (m : OnDay a u Z α) : OnDay a u Z' α := by
  rcases m with l|⟨i,k,v⟩
  · exact .inl l
  exact .inr ⟨i,k,Frame.dawn (h.extend i k) v⟩

end GMP.Search.City

/-!
# Composition of changes at distinct sites of one route
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

theorem Transition.join (h : Transition a u Z x y Z' x' y')
    (k : Transition a u Z' x' y' Z'' x'' y'') :
    Transition a u Z x y Z'' x'' y'' := by
  refine ⟨fun i s => Frame.join (h.extend i s) (k.extend i s),?_,h.grow.trans k.grow,
    fun l m => k.tickets l (h.tickets l m),?_⟩
  · intro i s j r
    by_cases e : (Z'.atSite i).tree.node j
    · exact ((k.extend i s).birth _ e.2).trans (h.newRow _ s _ ⟨e,r.2⟩)
    exact k.newRow _ s _ ⟨r.1,e⟩
  obtain ⟨P,l,r,t⟩ := h.arcs
  obtain ⟨Q,m,v,f⟩ := k.arcs
  refine ⟨fun p q => P p q ∨ Q p q,l.join m (fun _ _ => Iff.rfl),?_,?_⟩
  · intro p q
    rw [v,r,or_assoc]
  rintro p q (e|e)
  · exact (t _ _ e).imp k.day k.day
  exact f _ _ e

theorem Admission.transition (h : Stable a Z) (s : i ≤ a.K)
    (w : Admission a i u (Z.office i) x y b x' y') :
    Transition a u Z x y (Z.install i b) x' y' := by
  refine ⟨?_,?_,w.log.grow,fun _ p => p.install s (h.good i s) w,?_⟩
  · intro j t
    unfold State.atSite
    by_cases d : j = i
    · subst j
      rw [State.install_here]
      exact w.extend
    rw [State.install_other _ _ d]
    exact Frame.same (h.good _ t).wired.good.tiling.proper
  · intro j t f
    unfold State.atSite
    by_cases d : j = i
    · subst j
      rw [State.install_here]
      exact w.newRow f
    rw [State.install_other _ _ d]
    exact fun h => (h.2 h.1).elim
  obtain ⟨R,p,q,r⟩ := w.arcs
  refine ⟨R,p,?_,?_⟩
  · intro α β
    constructor
    · rintro ⟨j,t,d⟩
      by_cases e : j = i
      · subst j
        rw [State.install_here,q] at d
        exact d.imp_left fun l => ⟨i,s,l⟩
      rw [State.install_other _ _ e] at d
      exact .inl ⟨j,t,d⟩
    rintro (⟨j,t,d⟩|d)
    · refine ⟨j,t,?_⟩
      by_cases e : j = i
      · subst j
        rw [State.install_here,q]
        exact .inl d
      rwa [State.install_other _ _ e]
    refine ⟨i,s,?_⟩
    rw [State.install_here,q]
    exact .inr d
  have fd (p) (l : bornHere b.z.site (a.signal i u) p) : OnDay a u (Z.install i b) p := by
    refine l.imp_right fun m => ⟨i,s,?_⟩
    rwa [State.atSite,State.install_here]
  exact fun p q e => (r _ _ e).imp (fd p) (fd q)

end GMP.Search.City

/-!
# Exact suffix invariants for enabled route records
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

def names (p : List Flight.Row) (i : ℕ) :=
  ∃ e ∈ p, e.1 = i ∧ e.2.1 = true

def here (r : Flight.Row) (i : ℕ) :=
  r.1 = i ∧ r.2.1 = true

theorem names_cons : names (r :: p) i ↔ here r i ∨ names p i := by
  simp only [names,List.mem_cons,here]
  aesop

theorem names_nil : ¬names [] i := by simp [names]

abbrev Script (a : Station) (u : Signal) (T : Array Flight.Row) :=
  Flight.Script a.board a.N a.K a.H a.stride u.2 T

theorem names_iff (g : a.Valid) (h : Flight.legal a.N u.2) (q : Script a u T) :
    names T.toList i ↔ a.visits u i := by
  constructor
  · rintro ⟨e,m,w,k⟩
    obtain ⟨j,d⟩ := List.mem_iff_getElem?.mp m
    rw [Array.getElem?_toList] at d
    exact Flight.seen ⟨e,d,w,k⟩ q
  intro s
  obtain ⟨_,⟨e,m,w,k⟩,_⟩ := Flight.complete g.layout.toLayout g.step g.incident h q s
  exact ⟨e,List.mem_iff_getElem?.mpr ⟨_,Array.getElem?_toList.trans m⟩,w,k⟩

def Align (T : Array Flight.Row) (p : List Flight.Row) (n : ℕ) :=
  ∀ j < p.length, T[n+j]? = p[j]?

theorem Align.head (w : Align T (r :: p) n) :
    T[n]? = some r := w 0 (Nat.succ_pos _)

theorem Align.tail (w : Align T (r :: p) n) : Align T p (n+1) := by
  intro j k
  rw [show n+1+j=n+(j+1) by omega,w (j+1) (Nat.succ_lt_succ k),List.getElem?_cons_succ]

theorem Align.unique (w : Align T (r :: p) n) (g : a.Valid)
    (q : Script a u T) (m : r.2.1 = true) : ¬ names p r.1 := by
  rintro ⟨e,t,v,k⟩
  obtain ⟨j,z⟩ := List.mem_iff_getElem?.mp t
  have f := w.tail j (List.getElem?_eq_some_iff.mp z).choose
  have h := Flight.once g.layout.toLayout g.step q ⟨r,w.head,rfl,m⟩ ⟨e,f.trans z,v,k⟩
  omega

def Rolling (u : Signal) (Z : State) (p : List Flight.Row) :=
  ∀ i, names p i → (Z.office i).z.okay u.time

structure Advanced (u : Signal) (a : Station) (p : List Flight.Row) (Z Z' : State) : Prop where
  hit : ∀ i, names p i → (Z'.office i).z.history = (Z.office i).z.history ++ [a.signal i u] ∧
    (Z'.office i).z.okay (u.time+1)
  kept : ∀ i, ¬names p i → Z'.office i = Z.office i

end GMP.Search.City

/-!
# Checked distribution of a single itinerary row
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

abbrev Work := (ℕ × ℕ) × Signal
abbrev Progress := Work × Scene

def Station.work (a : Station) (u : Signal) : Work := ((a.N,a.g.threshold),u)

def Station.stage (a : Station) (u : Signal) (Z : State) (x : Tickets) (y : Batch) : Progress :=
  (a.work u,a.scene Z.store x y)

def record (z : Flight.Row × Progress) : Run Progress :=
  let e := z.1
  let w := z.2.1
  let u := w.2
  let q := u.2.2
  let f := (u.1,u.2.1,(e.2.2.1,q.2.1),e.2.2.2,q.1.2,q.2.2)
  Cost.branch (ret e.2.1)
    (fun _ => Cost.frame touch (w,(w.1,e.1,f),z.2.2))
    (fun _ => ret z.2)

def distribute := Each.run record Flight.blank

theorem record_checked : Checked Bit record := by certify_cost [touch_checked]

theorem distribute_checked : Checked Bit distribute :=
  Each.checked Flight.row_scalar record_checked _

attribute [local irreducible] touch

theorem record_kept (m : r.2.1 ≠ true) (w : Progress) : record (r,w) = (w,1) := by
  unfold record
  simp only [Cost.branch,ret,Bool.eq_false_iff.mpr m,Bool.false_eq_true,ite_false]

theorem record_enabled (q : Script a u T) (w : Align T (r :: p) n)
    (m : r.2.1 = true)
    (e : touch (a.key r.1 (a.signal r.1 u),a.scene Z.store x y) =
      (a.scene (Z.store.setIfInBounds r.1 b.z.pocket) x' y',d)) :
    record (r,a.stage u Z x y) =
      (a.stage u (Z.install r.1 b) x' y',d+1) := by
  have f := q.payload w.head
  simp only [record,Cost.branch,ret,m,ite_true,Cost.frame,Station.stage,f]
  change ((a.work u,(touch (a.key r.1 (a.signal r.1 u),a.scene Z.store x y)).1),
    0+(touch (a.key r.1 (a.signal r.1 u),a.scene Z.store x y)).2+1) = _
  rw [e,zero_add]
  rfl

end GMP.Search.City

/-!
# Queue preservation for a skipped or a first visit
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

theorem Advanced.skip (w : Advanced u a p Z Z') (m : r.2.1 ≠ true) :
    Advanced u a (r :: p) Z Z' := by
  constructor
  · intro i e
    rcases names_cons.mp e with l|l
    · exact (m l.2).elim
    exact w.hit i l
  exact fun i h => w.kept i (fun t => h (names_cons.mpr (.inr t)))

theorem Rolling.tail (w : Rolling u Z (r :: p)) :
    Rolling u Z p := fun i h => w i (names_cons.mpr (.inr h))

theorem Rolling.next (w : Rolling u Z (r :: p)) (n : ¬names p r.1) (b : Office) :
    Rolling u (Z.install r.1 b) p := by
  intro i h
  rw [State.install_other _ _ (show i ≠ r.1 from fun e => n (e ▸ h))]
  exact w.tail i h

theorem Advanced.next (w : Advanced u a p (Z.install r.1 b) Z') (m : r.2.1 = true)
    (n : ¬names p r.1) (g : Admission a r.1 u (Z.office r.1) x y b x' y') :
    Advanced u a (r :: p) Z Z' := by
  constructor
  · intro i h
    by_cases q : i = r.1
    · subst i
      rw [w.kept _ n,State.install_here]
      exact ⟨g.history,g.clock⟩
    rcases names_cons.mp h with d|d
    · exact (q d.1.symm).elim
    have e := w.hit _ d
    rwa [State.install_other _ _ q] at e
  intro i h
  rw [w.kept i (fun e => h (names_cons.mpr (.inr e)))]
  exact State.install_other _ _ (fun e => h (names_cons.mpr (.inl ⟨e.symm,m⟩)))

theorem step_bill (r : i ≤ a.K) (b : Office)
    (e : d+due a.g b.z x' y' ≤ due a.g (Z.office i).z x y+a.amount) :
    d+bill a (Z.install i b) x' y' ≤ bill a Z x y+a.amount := by
  have := credit_install r Z b
  unfold due at e
  unfold bill
  omega

end GMP.Search.City

/-!
# Amortized time for all enabled and skipped rows
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

attribute [local irreducible] touch record

theorem apply_spec (g : a.Valid) (h : Flight.legal a.N u.2)
    (q : Script a u T) (w : Align T p n)
    (m : Stable a Z) (s : Rolling u Z p) (x : Tickets) (y : Batch) :
    ∃ Z' x' y' d, Each.applyAll record p (a.stage u Z x y) =
      (a.stage u Z' x' y',d) ∧ Stable a Z' ∧
      Transition a u Z x y Z' x' y' ∧ Advanced u a p Z Z' ∧
      d+bill a Z' x' y' ≤ bill a Z x y+p.length*(a.amount+2) := by
  induction p generalizing Z x y n with
  | nil =>
    exact ⟨Z,x,y,0,rfl,m,m.skip _ _ _,⟨fun _ e => (names_nil e).elim,fun _ _ => rfl⟩,
      by simp⟩
  | cons r p ih =>
    by_cases e : r.2.1 = true
    · have i := g.bound (Flight.seen (i:=r.1) ⟨r,w.head,rfl,e⟩ q)
      have k := s r.1 (names_cons.mpr (.inl ⟨rfl,e⟩))
      obtain ⟨b,X,Y,D,j,v,f⟩ := (m.good _ i).visit g (m.data _ i) h k x y
      have un := w.unique g q e
      obtain ⟨B,C,E,F,j',m',t',r',z⟩ := ih w.tail (m.install i v.good) (s.next un b) X Y
      refine ⟨B,C,E,D+1+F+1,?_,m',(v.transition m i).join t',r'.next e un v,?_⟩
      · simp only [Each.applyAll,Cost.bind,record_enabled (b:=b) q w e j,j']
      have := step_bill i b f
      rw [List.length_cons,Nat.add_mul,one_mul]
      omega
    obtain ⟨B,C,E,F,j',m',t',r',z⟩ := ih w.tail m s.tail x y
    refine ⟨B,C,E,1+F+1,?_,m',t',r'.skip e,?_⟩
    · simp only [Each.applyAll,Cost.bind,record_kept e,j']
    rw [List.length_cons,Nat.add_mul,one_mul]
    omega

end GMP.Search.City


import GMP.Time.Search.DocketBase

/-!
# Ordered activation and arbitrary inherited lamps
-/

namespace GMP.Search.Docket

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {b c : System}
  {d f r n x y i j a k cost h : ℕ} {J J' B C E R : Mini.Rel}
  {g : Face} {v : Panel} {A : Events} {l : List Signal} {t : Phase} {m : Mini.Sample}

theorem only_plain (p : Cert.Front b d x E C J) (w : Equivalence E) (u : Paid b E R)
    (e : ∀ i j, ¬b.edges i j) : E = Eq ∧ R = fun _ _ => False := by
  constructor
  · have v := p.large _ eq_equivalence (fun _ _ h => (e _ _ h.1.1).elim)
    funext i j
    exact propext ⟨v _ _,fun z => z ▸ w.refl i⟩
  funext i j
  exact propext ⟨fun h => e _ _ (Cert.issued_edges u _ _ h),False.elim⟩

theorem old_light (p : Cert.Front b d x t.equiv C J) (w : Stored b t C g) (u : Ready b v)
    (hi : i < b.k) (z : Good (alter b false i)) (e : ∀ i j, ¬b.edges i j) :
    Stored (alter b false i) t C (wake (v.1,g,false,i)).1 := by
  obtain ⟨m,k⟩ := only_plain p w.shown.good w.funds e
  have f := Paid.initial z
  rw [← m,← k] at f
  exact ⟨⟨w.active.high,u.table.light w.active.low hi⟩,w.shown,w.copy,w.valid,f⟩

def kindle (p : Library X) (u : Bool) (z : Shelf X × Bool × ℕ) :=
  p.useJob (activateJob u) (z.1,z.2.1,0,z.2.2,0)

theorem kindle_checked (p : Library X) (u : Bool) : Checked Bit (kindle p u) := by
  unfold kindle; certify_cost [p.useJob_checked (activateJob u)]

def Light (q : Card) (u : Bool) (i : ℕ) :=
  ¬liveSlot q.b i ∧ Good (alter q.b u i) ∧ i < q.b.n ∧
    (u = false → (∀ j, q.b.low j → q.b.index j < q.b.index i) ∨ ∀ x y, ¬q.b.edges x y)

attribute [local irreducible] wake
theorem light_stored {u : Bool} (g : Held p q s) (f : front q d x J) (a : Light q u i) :
    Stored (alter q.b u i) q.stage q.scan (wake ((p.panel s).1,cache s q.b.up,u,i)).1 := by
  have hi := a.2.2.1.trans_le g.good.size
  cases u
  · rcases a.2.2.2 rfl with l|l
    · exact wake_spec (u:=false) (b:=q.b) (i:=i) g.ready g.stored hi (low_advances q.b i a.1 l) a.2.1
    exact old_light (b:=q.b) (d:=d) (x:=x) (J:=J) (i:=i) f g.stored g.ready hi a.2.1 l
  exact wake_spec (u:=true) (b:=q.b) (i:=i) g.ready g.stored hi (high_advances q.b i a.1) a.2.1

attribute [local irreducible] Library.useJob
theorem kindle_spec {u : Bool} (g : Held p q s) (f : front q d x J) (a : Light q u i) :
    ∃ z, kindle p u (s,q.b.up,i) = ((z,true),22) ∧ z.1 = s.1 ∧ Held p (q.openAt u i) z := by
  have h := activateJob_eq (p:=p.panel s) (d:=s.2.2.2) (v:=q.b.up) (n:=0) (i:=i) (j:=0) u
  have live : ∀ j, liveSlot (alter q.b u i) j → j < q.b.n := by
    intro j r
    have t := a.2.2.1
    cases u
    · rcases r with y|y|rfl
      · exact g.live _ (.inl y)
      · exact g.live _ (.inr y)
      exact t
    rcases r with (y|rfl)|y
    · exact g.live _ (.inl y)
    · exact t
    exact g.live _ (.inr y)
  refine ⟨_,p.useJob_eq (h:=activateJob u) (z:=(s,q.b.up,0,i,0)) h,rfl,?_⟩
  have c := light_stored g f a
  cases u <;> refine ⟨g.valid.reset _,?_,g.shown,live,g.targets⟩ <;>
    simp only [Card.openAt,Card.atGraph,cache,Library.reset,alter,Bool.false_eq_true,
      ite_false,ite_true,face_save] <;> exact c

end GMP.Search.Docket

/-!
# A reservation job on a pulled record
-/

namespace GMP.Search.Docket

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {b c : System}
  {d f r n x y i j a k cost h : ℕ} {J J' B C E R : Mini.Rel}
  {g : Face} {v : Panel} {A : Events} {l : List Signal} {t : Phase} {m : Mini.Sample}

def schedule (p : Library X) (z : Shelf X × Bool × ℕ) :=
  p.useJob settleJob (z.1,z.2.1,z.2.2,0,0)

theorem schedule_checked (p : Library X) : Checked Bit (schedule p) := by
  unfold schedule; certify_cost [p.useJob_checked settleJob]

attribute [local irreducible] Library.useJob calendar
theorem schedule_eq {u : Bool} (w : calendar (p.panel s,u,d,cache s u) = ((p.panel s,g,A),cost)) :
    schedule p (s,u,d) = ((setFace s u g,A),cost+7) := by
  have y := settleJob_eq (i:=0) (j:=0) (d:=s.2.2.2) w
  exact p.useJob_eq (h:=settleJob) (z:=(s,u,d,0,0)) y

attribute [local irreducible] schedule
theorem morning (u : Held p q s) (h : front q d x J) (e : d < q.b.day)
    (c : q.stage.Timely q.b) (r : ℕ) :
    ∃ z a t n, schedule p (s,q.b.up,q.b.day) = ((z,a),n) ∧ z.1 = s.1 ∧
      Held p (q.replace t q.scan) z ∧
      Stable (q.replace t q.scan) q.b.day 0 (Cert.union J q.b a.toList) ∧
      Cert.Batch q.b q.stage.issued t.issued a.toList ∧
      n+r*a.size+amount (q.replace t q.scan) r ≤ 279+amount q r := by
  obtain ⟨g,a,t,n,w,z,l,y,b,f⟩ := Cert.morning h u.stored u.ready e c r
  refine ⟨_,a,t,_,schedule_eq w,rfl,u.set z,⟨y,l⟩,b,?_⟩
  simp only [amount,Card.replace]
  omega

theorem quiet (u : Held p q s) (h : front q d x J) (c : ∀ i j, ¬q.stage.due i j) (r : ℕ) :
    ∃ z a t n, schedule p (s,q.b.up,0) = ((z,a),n) ∧ z.1 = s.1 ∧
      Held p (q.replace t q.scan) z ∧ Stable (q.replace t q.scan) d x J ∧
      Cert.Batch q.b q.stage.issued t.issued a.toList ∧ (∀ y ∈ a, y.1 = false) ∧
      n+r*a.size+amount (q.replace t q.scan) r ≤ 279+amount q r := by
  obtain ⟨g,a,t,n,w,z,l,y,b,v,f⟩ := Cert.quiet h u.stored u.ready c r
  refine ⟨_,a,t,_,schedule_eq w,rfl,u.set z,⟨y,l⟩,b,v,?_⟩
  simp only [amount,Card.replace]
  omega

def stamp (p : Library X) (z : Shelf X × Bool × ℕ × ℕ) :=
  p.useJob dueJob (z.1,z.2.1,0,z.2.2)

theorem stamp_checked (p : Library X) : Checked Bit (stamp p) := by
  unfold stamp; certify_cost [p.useJob_checked dueJob]

theorem stamp_spec (u : Held p q s) (e : i < q.b.k) (f : j < q.b.k) :
    ∃ z, stamp p (s,q.b.up,i,j) = ((z,true),21) ∧ z.1 = s.1 ∧ Held p (q.note i j) z := by
  have w := dueJob_eq (p:=p.panel s) (d:=s.2.2.2) (v:=q.b.up) (n:=0) (i:=i) (j:=j)
  exact ⟨_,p.useJob_eq (h:=dueJob) (z:=(s,q.b.up,0,i,j)) w,rfl,
    u.set (signal_spec u.ready u.stored e f)⟩

end GMP.Search.Docket

/-!
# A disappearing target pays for its output slot
-/

namespace GMP.Search.Docket

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {b c : System}
  {d f r n x y i j a k cost h : ℕ} {J J' B C E R : Mini.Rel}
  {g : Face} {v : Panel} {A : Events} {l : List Signal} {t : Phase} {m : Mini.Sample}

open Finset
variable {P Q T : Pred} {xs : List ℕ}

theorem visible_mem : i ∈ visible k P ↔ i < k ∧ P i := by simp [visible]

theorem tokens_open (k i : ℕ) (P : Pred) : tokens k (openR P i) ≤ tokens k P + 1 := by
  have u : visible k (openR P i) ⊆ insert i (visible k P) := by
    intro j v
    obtain ⟨a,r|r⟩ := visible_mem.mp v
    · exact mem_insert.mpr (.inr (visible_mem.mpr ⟨a,r⟩))
    exact mem_insert.mpr (.inl r)
  exact (card_le_card u).trans (card_insert_le ..)

theorem tokens_drop (h : Touch.Result k T P xs Q) :
    tokens k Q + xs.length = tokens k P := by
  have eq : visible k P = visible k Q ∪ xs.toFinset := by
    ext i
    rw [visible_mem,mem_union,visible_mem,List.mem_toFinset,h.left i]
    exact ⟨fun y => or_iff_not_imp_right.mpr (fun u => ⟨y.1,y.2,u⟩),
      fun y => y.elim (fun z => ⟨z.1,z.2.1⟩) (fun z =>
        ⟨((h.hits _).mp z).1,((h.hits _).mp z).2.2⟩)⟩
  have sep : Disjoint (visible k Q) xs.toFinset := by
    rw [Finset.disjoint_left]
    exact fun {i} t u => ((h.left _).mp (visible_mem.mp t).2).2 (List.mem_toFinset.mp u)
  rw [tokens,tokens,eq,card_union_of_disjoint sep,List.toFinset_card_of_nodup h.nodup]

def plant (p : Library X) (z : Shelf X × ℕ) :=
  p.useJob targetJob (z.1,false,0,z.2,0)

theorem plant_checked (p : Library X) : Checked Bit (plant p) := by
  unfold plant; certify_cost [p.useJob_checked targetJob]

attribute [local irreducible] Library.useJob

theorem plant_spec (w : Held p q s) (e : i < q.b.n) (r : ℕ) :
    ∃ z, plant p (s,i) = ((z,true),16) ∧ z.1 = s.1 ∧
      Held p (q.track (openR q.free i)) z ∧
      amount (q.track (openR q.free i)) r ≤ amount q r + (62+r) := by
  obtain ⟨v,u,g⟩ := targetJob_spec (v:=false) (n:=0) (j:=0) (d:=s.2.2.2)
    w.ready w.shown (e.trans_le w.good.size)
  refine ⟨_,p.useJob_eq (h:=targetJob) (z:=(s,false,0,i,0)) u,rfl,
    ⟨w.valid.reset _,w.stored,g,w.live,?_⟩,?_⟩
  · rintro j (m|rfl)
    · exact w.targets _ m
    exact e
  have v := Nat.mul_le_mul_left (62+r) (tokens_open q.b.k i q.free)
  rw [Nat.mul_add,mul_one] at v
  simp only [amount,Card.track]
  omega

end GMP.Search.Docket

/-!
# Grow scans the transposed incidence on a low activation
-/

namespace GMP.Search.Docket

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {b c : System}
  {d f r n x y i j a k cost h : ℕ} {J J' B C E R : Mini.Rel}
  {g : Face} {v : Panel} {A : Events} {l : List Signal} {t : Phase} {m : Mini.Sample}

def shed (p : Library X) (z : Shelf X × Bool × ℕ) :=
  p.useJob growJob (z.1,z.2.1,0,z.2.2,0)

theorem shed_checked (p : Library X) : Checked Bit (shed p) := by
  unfold shed
  certify_cost [p.useJob_checked growJob]

def reverse (b : System) : System := {b with up := !b.up}
def hits (b : System) (i : ℕ) := directedAt (reverse b) i

theorem backwards (b : System) (i j : ℕ) : hits b i j ↔ directedAt b j i := by
  unfold hits directedAt reverse
  cases b.up <;> rfl

attribute [local irreducible] Library.useJob

theorem shed_spec (w : Held p q s) (e : i < q.b.n) (r : ℕ) :
    ∃ z l P n, shed p (s,!q.b.up,i) = ((z,l),n) ∧ z.1 = s.1 ∧
      Held p (q.track P) z ∧ Touch.Result q.b.k (hits q.b i) q.free l.toList P ∧
      n+r*l.size+amount (q.track P) r ≤ 82+amount q r := by
  have read : Ready (reverse q.b) (p.panel s) :=
    ⟨w.ready.table,w.ready.entries,w.ready.levels⟩
  obtain ⟨v,l,P,n,u,g,k,a⟩ := growJob_spec (n:=0) (j:=0) (d:=s.2.2.2)
    read w.shown (e.trans_le w.good.size)
  have t : Touch.Result q.b.k (hits q.b i) q.free l.toList P := k
  refine ⟨_,l,P,_,p.useJob_eq (h:=growJob) (z:=(s,!q.b.up,0,i,0)) u,rfl,
    ⟨w.valid.reset _,w.stored,g,w.live,?_⟩,t,?_⟩
  · intro j h
    exact w.targets _ ((t.left _).mp h).1
  have y := congrArg ((62+r)*·) (tokens_drop t)
  rw [Nat.mul_add,Array.length_toList,Nat.add_mul 62 r l.size] at y
  simp only [amount,Card.track]
  omega

end GMP.Search.Docket

/-!
# One new high in a small graph
-/

namespace GMP.Search.Docket

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {b c : System}
  {d f r n x y i j a k cost h : ℕ} {J J' B C E R : Mini.Rel}
  {g : Face} {v : Panel} {A : Events} {l : List Signal} {t : Phase} {m : Mini.Sample}

def row (p : Library X) (z : Shelf X × Bool × ℕ × ℕ) :=
  p.useJob highJob (z.1,z.2.1,z.2.2.1,z.2.2.2,0)

def turn (p : Library X) (z : Shelf X × Bool × ℕ × ℕ) :=
  Cost.bind (Cost.frame (kindle p true) (z.2,z.1,z.2.1,z.2.2.2)) fun t =>
  Cost.bind (Cost.frame (row p) (t.1.1,t.2.1,t.1)) fun a =>
  Cost.bind (Cost.frame (schedule p) (a.2.2,a.2.1,a.1,0)) fun b =>
  ret (b.2.1,b.1,b.2.2)

theorem row_checked (p : Library X) : Checked Bit (row p) := by
  unfold row; certify_cost [p.useJob_checked highJob]

theorem turn_checked (p : Library X) : Checked Bit (turn p) := by
  unfold turn; certify_cost [kindle_checked p true,row_checked p,schedule_checked p]

attribute [local irreducible] Library.useJob kindle schedule Desk.fresh

theorem row_eq {u : Bool} (h : Desk.fresh ((p.panel s,u,d,cache s u),i) = ((p.panel s,g,A),cost)) :
    row p (s,u,d,i) = ((setFace s u g,A),cost+7) := by
  have y := highJob_eq (j:=0) (d:=s.2.2.2) h
  exact p.useJob_eq (h:=highJob) (z:=(s,u,d,i,0)) y

attribute [local irreducible] row

theorem row_spec (u : Held p q s) (h : Cert.Front b q.b.day x q.stage.equiv q.scan J)
    (e : Cert.Extension b q.b i) (m : q.b.high i) (l : x < q.b.index i) (r : ℕ) :
    ∃ z a w n, row p (s,q.b.up,q.b.day,i) = ((z,a),n) ∧ z.1 = s.1 ∧
      Held p (q.replace (across q.stage w) w.scan) z ∧
      front (q.replace (across q.stage w) w.scan) q.b.day (q.b.index i)
        (Cert.union J q.b a.toList) ∧
      Cert.Batch q.b q.stage.issued q.stage.issued a.toList ∧
      (∀ y ∈ a, y.1 = true ∧ y.2.2.1 = i) ∧
      n+r*a.size+amount (q.replace (across q.stage w) w.scan) r ≤ 256+amount q r := by
  have hi := (u.live _ (.inl m)).trans_le u.good.size
  obtain ⟨g,a,w,n,v,z,f,d,y,c⟩ := Cert.fresh h u.stored u.ready e m l hi r
  refine ⟨_,a,w,_,row_eq v,rfl,u.set z,f,d,y,?_⟩
  simp only [amount,Card.replace]
  omega

structure NewHigh (q : Card) (i x : ℕ) : Prop where
  valid : Light q true i
  future : x < q.b.index i
  recent : ∀ j, (alter q.b true i).edges i j → q.b.day ≤ q.b.date i j

theorem NewHigh.extension (e : NewHigh q i x) : Cert.Extension q.b (alter q.b true i) i := by
  have a := high_advances q.b i e.valid.1
  exact ⟨⟨fun _ _ p => a.included p,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
    fun p k => Or.resolve_left p.1 (fun u => k ⟨u,p.2⟩),e.recent _⟩

theorem turn_spec (u : Held p q s) (h : Stable q q.b.day x J) (e : NewHigh q i x) (r : ℕ) :
    ∃ z a l t C n, turn p (s,q.b.up,q.b.day,i) = ((z,a,l),n) ∧ z.1 = s.1 ∧
      Held p ((q.openAt true i).replace t C) z ∧
      Stable ((q.openAt true i).replace t C) q.b.day (q.b.index i)
        (Cert.union J q.b a.toList) ∧
      Cert.Batch (alter q.b true i) q.stage.issued q.stage.issued a.toList ∧
      (∀ y ∈ a, y.1 = true ∧ y.2.2.1 = i) ∧
      Cert.Batch (alter q.b true i) q.stage.issued t.issued l.toList ∧
      (∀ y ∈ l, y.1 = false) ∧
      n+r*(a.size+l.size)+amount ((q.openAt true i).replace t C) r ≤ 560+amount q r := by
  obtain ⟨z,v,l,b⟩ := kindle_spec u h.1 e.valid
  have active : (q.openAt true i).b.high i := Or.inr rfl
  obtain ⟨z',a,w,f,y,m,t,k,g,d,fee⟩ := row_spec b h.1 e.extension active e.future r
  obtain ⟨z'',l',t',n,eq,m',u',s',a',d',bill⟩ := quiet t k h.2.1 r
  refine ⟨z'',a,l',t',w.scan,22+(f+(n+0+1)+1)+1,?_,m'.trans (m.trans l),u',s',g,d,a',d',?_⟩
  · change row p (z,q.b.up,q.b.day,i) = _ at y
    change schedule p (z',q.b.up,0) = _ at eq
    simp only [turn,Cost.bind,Cost.frame,v,y,eq,ret]
  have a₀ : amount (q.openAt true i) r = amount q r := rfl
  rw [a₀] at fee
  rw [Nat.mul_add]
  simp only [Card.replace] at fee bill ⊢
  omega

end GMP.Search.Docket

/-!
# Installing a light and reading all newly reached targets
-/

namespace GMP.Search.Docket

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {b c : System}
  {d f r n x y i j a k cost h : ℕ} {J J' B C E R : Mini.Rel}
  {g : Face} {v : Panel} {A : Events} {l : List Signal} {t : Phase} {m : Mini.Sample}

def start (p : Library X) (u : Bool) (z : Shelf X × Bool × ℕ) :=
  Cost.bind (Cost.frame (kindle p u) (z.2.1,z)) fun y =>
  schedule p (y.2.1,y.1,0)

def grow (p : Library X) (z : Shelf X × Bool × ℕ) :=
  Cost.bind (Cost.neg z.2.1) fun t =>
  Cost.bind (Cost.frame (start p false) ((t,z.2.2),z)) fun y =>
  Cost.bind (Cost.frame (shed p) (y.2.2,y.2.1,y.1)) fun a =>
  ret (a.2.1,a.1,a.2.2)

theorem start_checked (p : Library X) (u : Bool) : Checked Bit (start p u) := by
  unfold start; certify_cost [kindle_checked p u,schedule_checked p]

theorem grow_checked (p : Library X) : Checked Bit (grow p) := by
  unfold grow; certify_cost [start_checked p false,shed_checked p]

structure FreshLamp (q : Card) (d : ℕ) (u : Bool) (i : ℕ) : Prop where
  toLight : Light q u i
  timely : ∀ {j k}, (alter q.b u i).edges j k → ¬ q.b.edges j k → d < q.b.date j k

variable {u : Bool}

theorem FreshLamp.frontier (e : FreshLamp q d u i) (h : front q d x J) :
    front (q.openAt u i) d x J := by
  have y : Cert.Kept q.b (alter q.b u i) := by
    cases u
    · exact ⟨fun _ _ p => ⟨p.1,.inl p.2.1,p.2.2⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    exact ⟨fun _ _ p => ⟨.inl p.1,p.2⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  apply Cert.Front.travel h y (.refl _) le_rfl le_rfl
  intro j k a c
  have m : q.b.date j k ≤ d := by cases u <;> exact c
  exact ⟨Classical.byContradiction fun z => (e.timely a z).not_ge m,m⟩

attribute [local irreducible] kindle schedule shed

theorem start_spec (g : Held p q s) (h : Stable q d x J) (e : FreshLamp q d u i) (r : ℕ) :
    ∃ z a t n, start p u (s,q.b.up,i) = ((z,a),n) ∧ z.1 = s.1 ∧
      Held p ((q.openAt u i).replace t q.scan) z ∧ Stable ((q.openAt u i).replace t q.scan) d x J ∧
      Cert.Batch (alter q.b u i) q.stage.issued t.issued a.toList ∧
      (∀ y ∈ a, y.1 = false) ∧
      n+r*a.size+amount ((q.openAt u i).replace t q.scan) r ≤ 302+amount q r := by
  obtain ⟨z,w,m,b⟩ := kindle_spec g h.1 e.toLight
  obtain ⟨y,a,t,n,v,l,k,j,f,r',bill⟩ := quiet b (e.frontier h.1) h.2.1 r
  refine ⟨y,a,t,22+n+1,?_,l.trans m,k,j,f,r',?_⟩
  · have eq : (q.openAt u i).b.up = q.b.up := by cases u <;> rfl
    rw [eq] at v
    simp only [start,Cost.bind,Cost.frame,w,v]
  have eq : amount (q.openAt u i) r = amount q r := by cases u <;> rfl
  rw [eq] at bill
  change n+r*a.size+amount ((q.openAt u i).replace t q.scan) r ≤ 279+amount q r at bill
  omega

attribute [local irreducible] start

theorem grow_spec (g : Held p q s) (h : Stable q d x J) (e : FreshLamp q d false i) (r : ℕ) :
    ∃ z a l t P n, grow p (s,q.b.up,i) = ((z,a,l),n) ∧ z.1 = s.1 ∧
      Held p (((q.openAt false i).replace t q.scan).track P) z ∧
      Stable (((q.openAt false i).replace t q.scan).track P) d x J ∧
      Cert.Batch (alter q.b false i) q.stage.issued t.issued a.toList ∧
      (∀ y ∈ a, y.1 = false) ∧
      Touch.Result q.b.k (hits q.b i) q.free l.toList P ∧
      n+r*(a.size+l.size)+amount (((q.openAt false i).replace t q.scan).track P) r ≤
        388+amount q r := by
  obtain ⟨z,a,t,n,w,m,b,k,f,v,c⟩ := start_spec g h e r
  obtain ⟨z',l,P,j,y,m',b',l',a'⟩ := shed_spec b e.toLight.2.2.1 r
  refine ⟨z',a,l,t,P,1+(n+(j+0+1)+1)+1,?_,m'.trans m,b',k,f,v,l',?_⟩
  · change shed p (z,!q.b.up,i) = _ at y
    simp only [grow,Cost.neg,Cost.bind,Cost.frame,w,y,ret]
  rw [Nat.mul_add]
  omega

end GMP.Search.Docket

/-!
# Creating an empty oriented record
-/

namespace GMP.Search.Docket

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {b c : System}
  {d f r n x y i j a k cost h : ℕ} {J J' B C E R : Mini.Rel}
  {g : Face} {v : Panel} {A : Events} {l : List Signal} {t : Phase} {m : Mini.Sample}

def blank (k : ℕ) (u : Bool) : Card :=
  ⟨⟨k,0,fun _ => default,u,fun _ => False,fun _ => False,0⟩,
    fun _ => 0,plain,Eq,fun _ => False⟩

def Card.more (q : Card) (id : ℕ) (e : Sample) : Card :=
  {q with
    b := {q.b with n := q.b.n+1,z := entered q.b.z q.b.n e},
    name := Mini.append q.name q.b.n id}

theorem blank_stable (k d x : ℕ) (u : Bool) (J : Mini.Rel) :
    Stable (blank k u) d x J := by
  have empty : ∀ i j, ¬(blank k u).b.edges i j := fun _ _ h => h.1
  exact ⟨Cert.initial empty,Cert.initially empty⟩

theorem blank_amount (k r : ℕ) (u : Bool) : amount (blank k u) r = 0 := by
  have z : visible k (fun _ => False) = ∅ := by ext; rw [visible_mem]; simp
  simp [amount,Cert.balance,blank,plain,Cert.fee_empty,tokens,z]

theorem create (p : Library X) (u : Bool) {T : Kit} (g : Kit.Valid k T) (w : 0 < k) :
    Held p (blank k u) (T,p.newNode T) := by
  let q := blank k u
  have v : p.Valid q.b.k q.b.n q.b.z q.name (T,p.newNode T) := (p.create_spec g w _ _).2.1
  have t : Good q.b :=
    ⟨Nat.zero_le _,⟨fun h => False.elim h.1,fun h => False.elim h.1,
      fun h => False.elim h.1,fun h => False.elim h.1⟩,fun _ h => False.elim h⟩
  refine ⟨v,?_,(Lights.dark k).high,fun _ h => False.elim (h.elim id id),
    fun _ h => False.elim h⟩
  have a := empty_spec v.ready t (fun _ h => h) (fun _ h => h)
  change Stored q.b plain Eq (cache (T,p.newNode T) u)
  have b : cache (T,p.newNode T) u = (Desk.empty T).1 := by cases u <;> rfl
  rw [b]
  exact a

theorem more_index (q : Card) (a : ℕ) (m : Sample) (i : ℕ) :
    (q.more a m).b.index i = if i = q.b.n then key m else q.b.index i := by
  simp only [Card.more,System.index,entered]
  split <;> rfl

theorem more_date (q : Card) (a : ℕ) (m : Sample)
    (x : i < q.b.n) (y : j < q.b.n) :
    (q.more a m).b.date i j = q.b.date i j := by
  simp only [Card.more,System.date,entered,ite_eq_right x.ne,ite_eq_right y.ne]

theorem more_rel (q : Card) (a : ℕ) (m : Sample) (R : Predicate Sample)
    (x : i < q.b.n) (y : j < q.b.n) :
    relate R (q.more a m).b.n (q.more a m).b.z i j ↔ relate R q.b.n q.b.z i j := by
  simp only [Card.more,relate,x,y,Nat.lt_succ_of_lt x,Nat.lt_succ_of_lt y,
    entered,ite_eq_right x.ne,ite_eq_right y.ne]

theorem more_directed (q : Card) (a : ℕ) (m : Sample) (x : i < q.b.n) (y : j < q.b.n) :
    directedAt (q.more a m).b i j ↔ directedAt q.b i j := by
  simp only [directedAt,flipR]
  rw [show (q.more a m).b.up = q.b.up from rfl]
  cases q.b.up
  · exact more_rel q a m _ x y
  exact more_rel q a m _ y x

end GMP.Search.Docket

/-!
# An unused slot preserves every issued event
-/

namespace GMP.Search.Docket

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {b c : System}
  {d f r n x y i j a k cost h : ℕ} {J J' B C E R : Mini.Rel}
  {g : Face} {v : Panel} {A : Events} {l : List Signal} {t : Phase} {m : Mini.Sample}

theorem more_edges (g : Held p q s) (a : ℕ) (m : Sample) :
    (q.more a m).b.edges = q.b.edges := by
  funext i j
  apply propext
  have h : q.b.high i → q.b.low j →
      (ahead (q.more a m).b.up (q.more a m).b.n (q.more a m).b.z i j ↔
        ahead q.b.up q.b.n q.b.z i j) := by
    intro y z
    have x := g.live _ (.inl y)
    have w := g.live _ (.inr z)
    exact and_congr (more_directed q a m x w) (more_rel q a m _ w x)
  exact ⟨fun u => ⟨u.1,u.2.1,(h u.1 u.2.1).mp u.2.2⟩,
    fun u => ⟨u.1,u.2.1,(h u.1 u.2.1).mpr u.2.2⟩⟩

theorem more_kept (g : Held p q s) (a : ℕ) (m : Sample) : Cert.Kept q.b (q.more a m).b :=
  ⟨by rw [more_edges g]; exact .refl _,fun v =>
    (more_date q _ _ (q.b.in_range v).1 (q.b.in_range v).2).symm,
    fun v => by rw [more_index,ite_eq_right (q.b.in_range v).1.ne],
    fun v => by rw [more_index,ite_eq_right (q.b.in_range v).2.ne]⟩

theorem more_good (g : Held p q s) (a : ℕ) (m : Sample) (space : q.b.n+1 ≤ q.b.k) :
    Good (q.more a m).b := by
  have p := g.good.ranked
  have mv := more_kept g a m
  refine ⟨space,?_,g.good.disjoint⟩
  have keep : ∀ i < q.b.n, (q.more a m).b.height i = q.b.height i := by
    intro i h
    simp only [System.height,Card.more,entered,ite_eq_right h.ne]
  constructor
  · intro i j k l e f h
    rw [more_edges g] at e f
    rw [← mv.high e,← mv.high f] at h
    rw [keep _ (q.b.in_range e).1,keep _ (q.b.in_range f).1]
    exact p.higher e f h
  · intro i j k l e f h
    rw [more_edges g] at e f
    rw [← mv.low e,← mv.low f] at h
    rw [keep _ (q.b.in_range e).2,keep _ (q.b.in_range f).2]
    exact p.lower e f h
  · intro i j k l e f h
    rw [more_edges g] at e f
    rw [← mv.high e,← mv.high f] at h
    exact p.high_unique e f h
  intro i j k l e f h
  rw [more_edges g] at e f
  rw [← mv.low e,← mv.low f] at h
  exact p.low_unique e f h

theorem more_advance (g : Held p q s) (a : ℕ) (m : Sample) :
    Advance q.b (q.more a m).b :=
  ⟨rfl,fun _ h => h,fun _ h => h,fun i h => by rw [more_index,ite_eq_right (g.live i h).ne],
    fun _ _ _ _ => by rw [more_edges g],fun _ _ _ h n => (n h).elim⟩

theorem more_closed (g : Held p q s) (a : ℕ) (m : Sample) (h : closed q) :
    closed (q.more a m) := by
  have eq : q.stage.pending (q.more a m).b = q.stage.pending q.b := by
    unfold Phase.pending; rw [more_edges g]
  refine ⟨h.1,?_⟩
  rintro ⟨i,hi,j,hj,y⟩
  have z : q.stage.reciprocal (q.more a m).b i j := y.1
  unfold Phase.reciprocal at z
  rw [eq] at z
  obtain ⟨ix,jx⟩ := q.b.in_range z.1.1.1
  apply h.2
  refine ⟨_,hi,_,hj,⟨⟨z.1.1,?_⟩,z.2.1,?_⟩,y.2⟩
  · intro k hk v w
    exact z.1.2 _ hk v ((more_rel q a m _ (q.b.in_range v.1).2 jx).mpr w)
  intro k hk v w
  exact z.2.2 _ hk v ((more_rel q a m _ (q.b.in_range v.1).1 ix).mpr w)

theorem more_stable (g : Held p q s) (a : ℕ) (m : Sample) (h : Stable q d x J) :
    Stable (q.more a m) d x J := by
  have y := more_kept g a m
  refine ⟨Cert.Front.travel h.1 y (.refl _) le_rfl le_rfl ?_,more_closed g a m h.2⟩
  intro i j e w
  rw [more_edges g] at e
  exact ⟨e,(y.date e).trans_le w⟩

end GMP.Search.Docket

/-!
# A single entry buys its share of both partitions
-/

namespace GMP.Search.Docket

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {b c : System}
  {d f r n x y i j a k cost h : ℕ} {J J' B C E R : Mini.Rel}
  {g : Face} {v : Panel} {A : Events} {l : List Signal} {t : Phase} {m : Mini.Sample}

def entryPrice (p : Library X) (k h r : ℕ) :=
  p.service.price*(h+1)+13+(226+r)*Cert.per k

theorem more_amount (q : Card) (a : ℕ) (m : Sample) (r : ℕ) :
    amount (q.more a m) r ≤ amount q r + (226+r)*Cert.per q.b.k := by
  have y := Nat.mul_le_mul_left (226+r)
    (Cert.fee_enter q.b.k q.b.n q.stage.equiv q.scan q.stage.issued)
  rw [Nat.mul_add] at y
  simp only [amount,Card.more,Cert.balance]
  omega

theorem enter_spec (g : Held p q s) (h : Stable q d x J) (a : ℕ) (m : Sample) (r : ℕ)
    (depth : q.b.k ≤ 2^n) (space : q.b.n+1 < q.b.k) (w : Allowed q.b.k m) :
    ∃ z v, p.enter (s,n,a,m) = (z,v) ∧ z.1 = s.1 ∧ Held p (q.more a m) z ∧
      Stable (q.more a m) d x J ∧ v+amount (q.more a m) r ≤
        amount q r + entryPrice p q.b.k n r := by
  obtain ⟨z,v,y,b,k,e⟩ := Library.enter_spec g.valid depth space w a
  have u := g.stored.advance (more_advance g a m) (more_good g a m space.le) g.stored.active
  refine ⟨_,v,y,rfl,⟨b,?_,?_,fun i p => Nat.lt_succ_of_lt (g.live i p),
    fun i p => Nat.lt_succ_of_lt (g.targets i p)⟩,more_stable g a m h,?_⟩
  · simp only [cache,k]
    exact u
  · rw [k]
    exact g.shown
  have y := more_amount q a m r
  unfold entryPrice
  omega

end GMP.Search.Docket

/-!
# Interpreting an installation code
-/

namespace GMP.Search.Docket

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {b c : System}
  {d f r n x y i j a k cost h : ℕ} {J J' B C E R : Mini.Rel}
  {g : Face} {v : Panel} {A : Events} {l : List Signal} {t : Phase} {m : Mini.Sample}

inductive Mode
| off
| target
| lamp (up : Bool)

def Mode.data : Mode → Bool × Bool
| off => (false,false)
| target => (false,true)
| lamp u => (true,u)

def Mode.result (q : Card) (i : ℕ) : Mode → Card
| off => q
| target => q.track (openR q.free i)
| lamp u => q.openAt u i

def Mode.ok (q : Card) (d i : ℕ) : Mode → Prop
| off => True
| target => i < q.b.n
| lamp u => FreshLamp q d u i

def Card.file (q : Card) (a : ℕ) (m : Sample) (c : Mode) :=
  c.result (q.more a m) q.b.n

def Card.record (q : Card) (t : Phase) := q.replace t q.scan

abbrev Init (X : Type) := Shelf X × Bool × ℕ × Bool × Bool

def idle (z : Shelf X) : Run (Shelf X × Events) :=
  Cost.extend z 0 (false,0,0,0)

def seedTarget (p : Library X) (z : Shelf X × ℕ) :=
  Cost.bind (plant p z) fun t => idle t.1

def install (p : Library X) (z : Init X) :=
  Cost.branch (ret z.2.2.2.1) (fun _ =>
    Cost.branch (ret z.2.2.2.2) (fun _ => start p true (z.1,z.2.1,z.2.2.1))
      (fun _ => start p false (z.1,z.2.1,z.2.2.1))) (fun _ =>
    Cost.branch (ret z.2.2.2.2) (fun _ => seedTarget p (z.1,z.2.2.1))
      (fun _ => idle z.1))

theorem idle_checked : Checked Bit (idle (X:=X)) := by certify_cost

theorem seedTarget_checked (p : Library X) : Checked Bit (seedTarget p) := by
  unfold seedTarget; certify_cost [plant_checked p,idle_checked]

theorem install_checked (p : Library X) : Checked Bit (install p) := by
  unfold install; certify_cost [start_checked p true,start_checked p false,seedTarget_checked p,
    idle_checked]

attribute [local irreducible] plant start

theorem idle_eq (s : Shelf X) : idle s = ((s,#[]),1) := by
  simp only [idle,Cost.extend,Cost.alloc,Array.replicate_zero]

theorem install_lamp (p : Library X) (s : Shelf X) (u v : Bool) (i : ℕ) :
    install p (s,v,i,(Mode.lamp u).data) =
      ((start p u (s,v,i)).1,(start p u (s,v,i)).2+2) := by
  cases u <;> simp only [install,Mode.data,Cost.branch,ret,Bool.false_eq_true,ite_false,
    ite_true,zero_add]

theorem install_spec {c : Mode} (g : Held p q s) (h : Stable q d x J)
    (w : c.ok q d i) (r : ℕ) :
    ∃ z e t n, install p (s,q.b.up,i,c.data) = ((z,e),n) ∧ z.1 = s.1 ∧
      Held p ((c.result q i).record t) z ∧ Stable ((c.result q i).record t) d x J ∧
      Cert.Batch (c.result q i).b q.stage.issued t.issued e.toList ∧
      (∀ y ∈ e, y.1 = false) ∧
      n+r*e.size+amount ((c.result q i).record t) r ≤ 304+r+amount q r := by
  cases c with
  | off =>
    refine ⟨s,#[],q.stage,3,?_,rfl,g,h,.empty,by simp,?_⟩
    · simp only [install,Mode.data,Cost.branch,ret,Bool.false_eq_true,ite_false,idle_eq]
    change 3+r*0+amount q r ≤ _
    omega
  | target =>
    obtain ⟨z,v,c,t,e⟩ := plant_spec (i:=i) g w r
    refine ⟨z,#[],q.stage,20,?_,c,t,h,.empty,by simp,?_⟩
    · simp only [install,Mode.data,Cost.branch,ret,Bool.false_eq_true,ite_false,ite_true,
        seedTarget,Cost.bind,v,idle_eq]
    change 20+r*0+amount (q.track (openR q.free i)) r ≤ _
    omega
  | lamp u =>
    obtain ⟨z,a,t,n,w,m,b,k,f,v,l⟩ := start_spec (u:=u) (i:=i) g h w r
    refine ⟨z,a,t,n+2,?_,m,b,k,f,v,?_⟩
    · rw [install_lamp,w]
    change n+2+r*a.size+amount ((q.openAt u i).replace t q.scan) r ≤ _
    omega

end GMP.Search.Docket

/-!
# A complete scalar registration
-/

namespace GMP.Search.Docket

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {b c : System}
  {d f r n x y i j a k cost h : ℕ} {J J' B C E R : Mini.Rel}
  {g : Face} {v : Panel} {A : Events} {l : List Signal} {t : Phase} {m : Mini.Sample}

abbrev Tag := Bool × Bool
abbrev Label := (Bool × ℕ × Tag) × ℕ × Sample
abbrev Registration (X : Type) := Shelf X × Label

def label (u : Bool) (n a : ℕ) (m : Sample) (c : Mode) : Label :=
  ((u,n,c.data),a,m)

def enroll (p : Library X) (z : Registration X) :=
  Cost.bind (Cost.size z.1.2.1.2) fun i =>
  Cost.bind (Cost.frame p.enter ((z.2.1.1,i,z.2.1.2.2),z.1,z.2.1.2.1,z.2.2)) fun y =>
  Cost.bind (Cost.frame (install p) (y.1.2.1,y.2,y.1)) fun t =>
  ret (t.2.1,t.1,t.2.2)

theorem enroll_checked (p : Library X) : Checked Bit (enroll p) := by
  unfold enroll; certify_cost [p.enter_checked,install_checked p]

attribute [local irreducible] Library.enter install

theorem enroll_eq {u : Bool} {c : Mode} {v : Shelf X} (j : s.2.1.2.size = i)
    (e : p.enter (s,n,a,m) = (z,k)) (w : install p (z,u,i,c.data) = ((v,A),h)) :
    enroll p (s,label u n a m c) = ((v,i,A),k+h+4) := by
  simp only [enroll,label,Cost.size,j,Cost.bind,Cost.frame,e,w,ret,Prod.mk.injEq,true_and]
  omega

theorem enroll_spec {c : Mode} (g : Held p q s) (h : Stable q d x J) (a : ℕ) (m : Sample)
    (r : ℕ) (depth : q.b.k ≤ 2^n) (space : q.b.n+1 < q.b.k) (w : Allowed q.b.k m)
    (y : c.ok (q.more a m) d q.b.n) :
    ∃ z e t l, enroll p (s,label q.b.up n a m c) = ((z,q.b.n,e),l) ∧ z.1 = s.1 ∧
      Held p ((q.file a m c).record t) z ∧ Stable ((q.file a m c).record t) d x J ∧
      Cert.Batch (q.file a m c).b q.stage.issued t.issued e.toList ∧
      (∀ y ∈ e, y.1 = false) ∧
      l+r*e.size+amount ((q.file a m c).record t) r ≤
        amount q r + entryPrice p q.b.k n r + 308+r := by
  obtain ⟨z,v,i,b,j,l,f⟩ := enter_spec g h a m r depth space w
  obtain ⟨z',e,t,k,w',b',j',l',d',v',f'⟩ := install_spec j l y r
  refine ⟨z',e,t,_,enroll_eq g.valid.size i w',b'.trans b,j',l',d',v',?_⟩
  unfold Card.file
  omega

end GMP.Search.Docket


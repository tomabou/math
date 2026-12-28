import GMP.Time.Search.OriginScan

/-!
# The marks and times of the initial roots
-/

namespace GMP.Search.Origin

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

theorem roots_only (h : Read (initial G.matrix s) x u) :
    u ∈ (config G.matrix s).roots.filter Tags.active := by
  have v : u ∈ (VL.init (config G.matrix s).roots).bucket (level x) := VL.member h
  by_cases p : level x = 0
  · simp [VL.init,p] at v
    exact List.mem_filter.mpr ⟨v,rfl⟩
  simp [VL.init,p] at v

theorem pending (p : Quire.Board E G s q.data.rows)
    (r : q.Ready G s (initial G.matrix s) Physical.unit)
    (d : Listed E B G s q.data.rows (2*m)) :
    Pending E B G s (initial G.matrix s) Physical.unit q
      ((config G.matrix s).roots.filter Tags.active) := by
  refine ⟨p,r,?_,fun _ _ h => d.done (input_lt h) h,?_,?_⟩
  · intro W e
    obtain ⟨i,u,c,_,h,rfl⟩ := d.valid e
    exact .inl ⟨i,u,c,h,rfl⟩
  · exact fun _ _ h keep => (keep (roots_only h)).elim
  intro u _ W e eq
  obtain ⟨i,v,c,l,_,rfl⟩ := d.valid e
  have pos := Names.positive u
  change i+1 = E.bound+num u at eq
  rw [p.size] at eq
  unfold Tree.capacity at eq
  omega

theorem timely (E : District.Config) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (empty : V.C.L = fun _ => False) :
    Timetable E G s (initial G.matrix s) Physical.unit V true
      ((config G.matrix s).roots.filter Tags.active) := by
  intro u h
  obtain ⟨i,y⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp h).1
  refine ⟨atSlot 0 i,y,by rw [empty]; exact id,by simp,?_⟩
  intro _ _ _ h'
  rw [empty] at h'
  exact h'.elim

end GMP.Search.Origin

/-!
# Issuing all fixed and root registrations on a single clock
-/

namespace GMP.Search.Origin

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

def run (lib : GMP.Search.Desk.Library X) (z : Roll.Data × Bindery.Desk X) :=
  Cost.bind (Cost.frame (targets lib) z) fun a =>
    Bindery.add lib true a

theorem checked (lib : GMP.Search.Desk.Library X) : Checked Bit (run lib) := by
  certify_cost [targets_checked lib,add_checked lib true]

attribute [local irreducible] targets Bindery.add

theorem spec (p : Quire.Board E G s q.data.rows)
    (r : q.Ready G s (initial G.matrix s) Physical.unit)
    (w : Calendar.OK lib E B V) (h : ∀ W, ¬B.U W)
    (s₀ : B.clock = 1) (empty : V.C.L = fun _ => False) :
    let A := Tags.roots (config G.matrix s)
    ∃ B' V' c, run lib (A,desk E B V q) = ((A,desk E B' V' q),c) ∧
      Arrive.Ready lib E B' V' G s (initial G.matrix s) Physical.unit q ∧
      Flow lib E B B' V V' true (2*m+n) c (9+(2*m+n)*Bindery.rate lib E) := by
  let A := Tags.roots (config G.matrix s)
  have l : A.size = (config G.matrix s).roots.length := by simp [A,Tags.roots,Roll.encode]
  have sz := Change.First.length G.matrix s
  obtain ⟨D,Z,i,e,d,y⟩ := targets_eq p r w h
  have rs : D.clock+(config G.matrix s).roots.length ≤
      Arrive.allowance (initial G.matrix s) := by
    have := y.count
    unfold Arrive.allowance
    omega
  have rl : D.clock+(config G.matrix s).roots.length ≤ Calendar.rooms E :=
    rs.trans (Arrive.allowance_le p.pitch _)
  obtain ⟨B',V',c,a,t,v⟩ := enroll y.ok (pending p r d) (roots_once G.matrix s)
    (timely E G s (y.low.trans empty)) rl
    (rfl : A = Roll.encode Tags.zero Tags.active (config G.matrix s).roots)
  have space := v.count
  rw [l] at space
  refine ⟨B',V',i+c+1,?_,⟨t,v.ok,space.trans rs⟩,
    (y.plus v).grow (by omega) ?_⟩
  · simp only [run,Cost.bind,Cost.frame,e,a,A]
  have b := Nat.mul_le_mul_right (Bindery.rate lib E) (l.trans_le sz)
  rw [Nat.add_mul]
  omega

end GMP.Search.Origin

/-!
# The calendar credit, funded by unused labels
-/

namespace GMP.Search.Purse

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

variable {J J' : Shelf JoinKey} {D' : Shelf GrowKey} {a a' d h p p' : ℕ}

def fee (lib : GMP.Search.Desk.Library X) (E : District.Config) (N : ℕ) :=
  Bindery.rate lib E + 2*Tolls.rate N + 1200

noncomputable def unused (lib : GMP.Search.Desk.Library X) (E : District.Config) (t : Body n m) :=
  (Tree.capacity n m - (Routes.labels t).card) * fee lib E (Tree.capacity n m)

noncomputable def hold (lib : GMP.Search.Desk.Library X) (E : District.Config)
    (B : District.Book) (V : Calendar.Clock X) (t : Body n m) (p : ℕ) :=
  Coffer.credit lib E B V + Quire.balance E t V.C + unused lib E t + p

theorem release (e : Move G s k t T f f' q q' o)
    (lib : GMP.Search.Desk.Library X) (E : District.Config) :
    unused lib E t =
      unused lib E T + o.2.size*Bindery.rate lib E +
        o.2.size*(2*Tolls.rate (Tree.capacity n m)) + o.2.size*1200 := by
  have a : Tree.capacity n m-(Routes.labels t).card =
      (Tree.capacity n m-(Routes.labels T).card) + o.2.size := by
    have := e.growth
    have := Cuts.label_room n m T
    omega
  unfold unused
  rw [a,Nat.add_mul]
  simp only [fee,Nat.mul_add,Nat.add_assoc]

theorem upload (e : Move G s k t T f f' q q' o)
    (w : Flow lib E B B' V V' hot o.2.size c (4+o.2.size*Bindery.rate lib E))
    (y : d + p' ≤ 250 + p + o.2.size*(2*Tolls.rate (Tree.capacity n m))) :
    c+d+900 + hold lib E B' V' T p' ≤ hold lib E B V t p := by
  have g := release e lib E
  have u : Quire.balance E T V'.C ≤ Quire.balance E t V.C := less_balance E e w.low
  have := w.paid
  have := e.positive
  unfold hold
  omega

end GMP.Search.Purse

/-!
# Moving either cursor and discharging a day
-/

namespace GMP.Search.Purse

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Bindery

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

variable {J J' : Shelf JoinKey} {D' : Shelf GrowKey} {a d h p p' : ℕ}

theorem low
    (v : c + Morning.budget lib E B G s k t (V',j,D') ≤
      18 + Morning.budget lib E B G s k t (V,i,D)) :
    c + hold lib E B V' t (lowerPay G s k t D') ≤
      18 + hold lib E B V t (lowerPay G s k t D) := by
  simp only [Morning.budget] at v
  unfold hold Coffer.credit
  omega

theorem high (l : V'.C.L = V.C.L)
    (v : c + (Calendar.funds lib E B V' + p') ≤
      a + (Calendar.funds lib E B V + p)) :
    c + hold lib E B V' t p' ≤ a + hold lib E B V t p := by
  unfold hold Coffer.credit
  rw [Quire.same_balance E t l]
  omega

theorem next (d : Idle.Change lib E B V V' k r c)
    (t : Body n m) (p : ℕ) :
    c + hold lib E B V' t p ≤ 2*Calendar.fee r+41 + hold lib E B V t p := by
  apply high d.low
  have := d.paid
  omega

def startFee (lib : GMP.Search.Desk.Library X) (E : District.Config)
    (n m : ℕ) (P : Wire.Batch) :=
  Calendar.base E P + 9 + (2*m+n)*Bindery.rate lib E +
    2300000 * Tree.capacity n m + Tree.capacity n m * fee lib E (Tree.capacity n m) + toll n m

theorem beginDay {P : Wire.Batch} (init : City.Empty E.a B.Z P)
    (s₀ : Calendar.Boot lib E B V P d)
    (w : Flow lib E B B' V V' true (2*m+n) c (9+(2*m+n)*Bindery.rate lib E))
    (t : Body n m) :
    d+c+hold lib E B' V' t (toll n m) ≤ startFee lib E n m P := by
  have e : Coffer.credit lib E B V = Calendar.funds lib E B V := by
    simp [Coffer.credit,init.reserve,init.ticketReserve_zero]
  have h := w.paid
  rw [e] at h
  have := s₀.paid
  have := Quire.budget E t V'.C
  have b : unused lib E t ≤ Tree.capacity n m * fee lib E (Tree.capacity n m) :=
    Nat.mul_le_mul_right _ (Nat.sub_le ..)
  unfold hold startFee
  omega

end GMP.Search.Purse


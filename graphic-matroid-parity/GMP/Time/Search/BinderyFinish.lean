import GMP.Time.Search.BinderyFlow

/-!
# Bounds on identifiers and the schedule of a slot
-/

namespace GMP.Search.Bindery

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

theorem pin_id (h : U.pin = W.pin) : U.id = W.id := (Wire.Pin.pole.inj h).2

theorem input_lt (e : AtInput G s j u) : j < 2*m := by
  have h : (config G.matrix s).input[j]? = some u := e
  have d : (config G.matrix s).input.length = 2*m := Reverse.input_size
  exact d ▸ (List.getElem?_eq_some_iff.mp h).choose

theorem target_fits (a : Quire.Board E G s R) (e : AtInput G s j u) (c : ℕ) :
    District.Fits E (Quire.target E G s R j u c) := by
  have lt := input_lt e
  have r := a.room
  have k : j+1 ≤ E.bound := by rw [a.size]; unfold Tree.capacity; omega
  have zero : 0 < E.limit := by rw [a.limit]; omega
  refine ⟨Nat.succ_pos _,?_,zero,zero,?_,iff_of_true rfl k⟩
  · change j+1 < E.radius
    rw [a.size] at k
    unfold Tree.capacity at *
    omega
  change 0 = Relay.height E.pitch 0
  simp [Relay.height]

theorem item_fits (a : Quire.Board E G s R) (w : q.Ready G s t f)
    (e : Read t x u) (c : ℕ) : District.Fits E (item E G s R f x u c) := by
  have h := a.time w e.has
  have l := a.small w e.has
  have p := Names.positive u
  have b := Names.bound u
  have r := a.room
  have m : E.pitch = E.bound+1 := a.pitch.trans (congrArg Nat.succ a.size.symm)
  have scaled := Nat.mul_le_mul_left E.pitch (show level x < E.pitch by omega)
  rw [Nat.mul_succ] at scaled
  refine ⟨Nat.add_pos_right _ p,?_,?_,?_,(Relay.height_name l).symm,?_⟩
  · change E.bound+num u < E.radius
    rw [a.size]
    omega
  · change Relay.name E.pitch x < E.limit
    rw [a.limit,pow_two,Relay.name]
    omega
  · change 2*level x < E.limit
    rw [a.limit]
    nlinarith
  exact iff_of_false (name_pos E x) (Nat.lt_add_of_pos_right p).not_ge

end GMP.Search.Bindery

/-!
# A partially installed roll of current names
-/

namespace GMP.Search.Bindery

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

structure Pending (E : District.Config) (B : District.Book)
    (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (t : Body n m)
    (f : Chart n m) (q : Change.Core) (L : List (Node n m)) : Prop where
  board : Quire.Board E G s q.data.rows
  ready : q.Ready G s t f
  valid : ∀ ⦃W⦄, B.U W → Original E G s q.data.rows W ∨ Current E G s q.data.rows t f W
  initial : ∀ ⦃j u⦄, AtInput G s j u → ∃ c, B.U (Quire.target E G s q.data.rows j u c)
  current : ∀ ⦃x u⦄, Read t x u → u ∉ L → ∃ c, B.U (item E G s q.data.rows f x u c)
  absent : ∀ ⦃u⦄, u ∈ L → ∀ ⦃W⦄, B.U W → W.id ≠ E.bound+num u

theorem Pending.done (p : Pending E B G s t f q []) : Archive E B G s t f q :=
  ⟨p.board,p.ready,p.valid,p.initial,fun _ _ h => p.current h (by simp)⟩

namespace Pending
variable (p : Pending E B G s t f q (u::L))
include p

theorem advance (h : Read t x u) (ne : u ∉ L)
    (m : B'.U = City.post B.U (item E G s q.data.rows f x u B.clock)) :
    Pending E B' G s t f q L := by
  refine ⟨p.board,p.ready,?_,?_,?_,?_⟩
  · intro W v
    rw [m] at v
    rcases v with v|rfl
    · exact p.valid v
    exact .inr ⟨x,u,_,h,rfl⟩
  · intro j w e
    obtain ⟨i,k⟩ := p.initial e
    exact ⟨i,by rw [m]; exact Or.inl k⟩
  · intro y w e l
    by_cases eq : w = u
    · subst w
      obtain rfl := Quire.same p.ready h e
      exact ⟨_,by rw [m]; exact Or.inr rfl⟩
    obtain ⟨i,k⟩ := p.current e (by simp [eq,l])
    exact ⟨i,by rw [m]; exact Or.inl k⟩
  intro v hv W e
  rw [m] at e
  rcases e with e|rfl
  · exact p.absent (List.mem_cons_of_mem _ hv) e
  exact fun i => ne (Names.injective (Nat.add_left_cancel i) ▸ hv)

theorem fresh (h : Read t x u) :
    District.Fresh E B (item E G s q.data.rows f x u B.clock) := by
  have side : Geometry.Base G s u (f u) := p.ready.directory.physical.side u
  refine ⟨item_fits p.board p.ready h _,rfl,p.board.legal side _ _ _ _,
    fun v ev eq => p.absent List.mem_cons_self ev (pin_id eq),?_⟩
  intro _ W e y
  rcases p.valid e with ⟨_,_,_,_,rfl⟩|⟨z,v,c,t',rfl⟩
  · exact name_pos E x y.symm
  have same : z = x := by
    have d := congrArg (Relay.get E.pitch) y
    change Relay.get E.pitch (Relay.name E.pitch z) = Relay.get E.pitch (Relay.name E.pitch x) at d
    rw [Relay.get_name (p.board.small p.ready t'.has),
      Relay.get_name (p.board.small p.ready h.has)] at d
    exact d
  subst z
  obtain rfl := t'.unique h
  exact p.absent List.mem_cons_self e rfl

end Pending

end GMP.Search.Bindery

/-!
# Release into the clock without registering a past event
-/

namespace GMP.Search.Bindery

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

structure Timely (E : District.Config) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : Body n m) (f : Chart n m) (V : Calendar.Clock X) (hot : Bool)
    (x : Position) (u : Node n m) : Prop where
  slot : Read t x u
  asleep : ¬V.C.L (Relay.name E.pitch x)
  cold : hot = false → V.x < Relay.name E.pitch x ∧ V.d < 2*level x
  release : ∀ ⦃y v⦄, Read t y v → V.C.L (Relay.name E.pitch y) →
    Physical.value (baseAt G s) (f u) (f v) ≠ 0 →
    V.d < level x + level y ∨
      (V.d = level x + level y ∧ hot = false ∧ V.x < Relay.name E.pitch x)

theorem Timely.after (p : Timely E G s t f V hot x u) {d : ℕ}
    (w : Flow lib E B B' V V' hot l c d) :
    Timely E G s t f V' hot x u := by
  refine ⟨p.slot,by rw [w.low]; exact p.asleep,?_,?_⟩
  · rw [w.same,w.day]
    exact p.cold
  intro y v e r
  rw [w.low] at r
  rw [w.day,w.same]
  exact p.release e r

theorem Pending.release (p : Pending E B G s t f q (u::L))
    (a : Timely E G s t f V hot x u) (r : B.clock < Calendar.rooms E) :
    Calendar.ReleaseAt E B V (item E G s q.data.rows f x u B.clock) hot := by
  refine ⟨p.fresh a.slot,⟨fun _ => by rw [Chill.low]; exact a.asleep,?_⟩,
    fun b => ⟨(a.cold b).1,(a.cold b).2,r⟩⟩
  intro W b hU ax by' nz op on h _
  rw [Chill.low] at on
  rcases p.valid hU with ⟨_,_,_,_,rfl⟩|⟨y,v,c,r',rfl⟩
  · exact (op rfl).elim
  have l : Geometry.Base G s u (f u) := p.ready.directory.physical.side u
  have m : Geometry.Base G s v (f v) := p.ready.directory.physical.side v
  have hit := (p.board.exact l m (E.bound+num u) (Relay.name E.pitch x) (level x) B.clock
    (E.bound+num v) (Relay.name E.pitch y) (level y) c).mp ⟨b,ax,by',h⟩
  change Relay.atTime V.d V.x < Relay.due E.pitch (Relay.name E.pitch x) (Relay.name E.pitch y) ∧
    ((Chill.set V.C hot (Relay.name E.pitch x)).H (Relay.name E.pitch x) →
      V.d < level x + level y)
  rw [Relay.due,Relay.atTime_lt,Relay.day,Relay.height_name (p.board.small p.ready a.slot.has),
    Relay.height_name (p.board.small p.ready r'.has),Chill.mark _ _ (name_pos E x)]
  rcases a.release r' on hit with e|⟨e,k,z⟩
  · exact ⟨.inl e,fun _ => e⟩
  exact ⟨.inr ⟨e,z⟩,fun h => (Bool.false_ne_true (k.symm.trans h)).elim⟩

end GMP.Search.Bindery

/-!
# Advancing the roster by a marked or unmarked label
-/

namespace GMP.Search.Bindery

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

def tariff (lib : GMP.Search.Desk.Library X) (E : District.Config) := Coffer.price lib E + 60

theorem roll_one (w : Calendar.OK lib E B V)
    (p : Pending E B G s t f q (u::L)) (ne : u ∉ L)
    (a : Timely E G s t f V hot x u) (r : B.clock < Calendar.rooms E)
    (e : live u = true) (lev : Node n m → ℕ) :
    ∃ B' V' c, roll lib hot (Roll.mark lev live u,desk E B V q) = (desk E B' V' q,c) ∧
      Pending E B' G s t f q L ∧ Flow lib E B B' V V' hot 1 c (tariff lib E) := by
  obtain ⟨i,m,b⟩ := signal_eq p.ready a.slot E B V
  obtain ⟨B',V',j,d,h⟩ := Coffer.spec w (p.release a r)
  have y := insert_eq m d
  refine ⟨B',V',0+(i+j+2)+1,?_,p.advance a.slot ne h.present,
    (Flow.one h).grow le_rfl (by unfold tariff; omega)⟩
  simp only [roll,Roll.mark,e,Cost.branch,ret,ite_true,y]

def Timetable (E : District.Config) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : Body n m) (f : Chart n m) (V : Calendar.Clock X) (hot : Bool)
    (L : List (Node n m)) := ∀ u ∈ L, ∃ x, Timely E G s t f V hot x u

theorem roll_mark (w : Calendar.OK lib E B V)
    (p : Pending E B G s t f q ((u::xs).filter live)) (ne : u ∉ xs)
    (a : Timetable E G s t f V hot ((u::xs).filter live))
    (r : B.clock < Calendar.rooms E) (lev : Node n m → ℕ) :
    ∃ B' V' c, roll lib hot (Roll.mark lev live u,desk E B V q) = (desk E B' V' q,c) ∧
      Pending E B' G s t f q (xs.filter live) ∧
      Flow lib E B B' V V' hot 1 c (tariff lib E) := by
  cases e : live u
  · simp only [List.filter_cons,e,Bool.false_eq_true,ite_false] at p
    refine ⟨_,_,1,?_,p,(Flow.zero w hot).grow (Nat.zero_le _) (by unfold tariff; omega)⟩
    simp only [roll,Roll.mark,e,Cost.branch,ret,Bool.false_eq_true,ite_false]
  simp only [List.filter_cons,e,ite_true] at p a
  obtain ⟨x,m⟩ := a u List.mem_cons_self
  exact roll_one w p (fun h => ne (List.mem_filter.mp h).1) m r e lev

end GMP.Search.Bindery

/-!
# The total corrected release account for one physical roll
-/

namespace GMP.Search.Bindery

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

theorem many (w : Calendar.OK lib E B V)
    (p : Pending E B G s t f q (xs.filter live)) (nd : xs.Nodup)
    (a : Timetable E G s t f V hot (xs.filter live))
    (r : B.clock + xs.length ≤ Calendar.rooms E) (lev : Node n m → ℕ) :
    ∃ B' V' c, Each.applyAll (roll lib hot) (xs.map (Roll.mark lev live)) (desk E B V q) =
      (desk E B' V' q,c) ∧ Archive E B' G s t f q ∧
      Flow lib E B B' V V' hot xs.length c (xs.length * (tariff lib E+1)) := by
  induction xs generalizing B V with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul]
    exact ⟨B,V,0,rfl,p.done,Flow.zero w hot⟩
  | cons u xs ih =>
    rw [List.length_cons] at r
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨U,W,i,e,P,h⟩ := roll_mark w p ne a (by omega) lev
    have tail : Timetable E G s t f W hot (xs.filter live) := by
      intro v t'
      obtain ⟨v',m⟩ := List.mem_filter.mp t'
      obtain ⟨y,k⟩ := a v (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ v',m⟩)
      exact ⟨y,k.after h⟩
    obtain ⟨D,Z,d,l,y,k⟩ := ih h.ok P nd' tail (by have := h.count; omega)
    refine ⟨D,Z,i+d+1,?_,y,(h.plus k).grow (by rw [List.length_cons]; omega) ?_⟩
    · simp only [List.map_cons,Each.applyAll,Cost.bind,e,l]
    rw [List.length_cons,Nat.succ_mul]
    omega

def rate (lib : GMP.Search.Desk.Library X) (E : District.Config) := tariff lib E+4

theorem enroll (w : Calendar.OK lib E B V)
    (p : Pending E B G s t f q (xs.filter live)) (nd : xs.Nodup)
    (a : Timetable E G s t f V hot (xs.filter live))
    (r : B.clock + xs.length ≤ Calendar.rooms E)
    {arr : Roll.Data} (d : arr = Roll.encode lev live xs) :
    ∃ B' V' c, add lib hot (arr,desk E B V q) = ((arr,desk E B' V' q),c) ∧
      Archive E B' G s t f q ∧
      Flow lib E B B' V V' hot arr.size c (4+arr.size*rate lib E) := by
  obtain ⟨B',V',c,e,y,h⟩ := many w p nd a r lev
  subst arr
  have len : (Roll.encode lev live xs).size = xs.length := by simp [Roll.encode]
  refine ⟨B',V',c+4+3*xs.length,?_,y,h.grow len.ge ?_⟩
  · rw [add,Each.run_eq,len]
    simp only [Roll.encode,List.toList_toArray,e]
  rw [len,rate,Nat.mul_add,Nat.mul_add]
  omega

end GMP.Search.Bindery


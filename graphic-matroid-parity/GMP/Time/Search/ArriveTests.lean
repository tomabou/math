import GMP.Time.Search.BinderyFinish

/-!
# Transferring a complete registration through an actual HI mutation
-/

namespace GMP.Search.Arrive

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

variable (e : Move G s k t T f f' q q' o)
include e

theorem old_item (h : Read t x u) (c : ℕ) (E : District.Config) :
    item E G s q'.data.rows f' x u c = item E G s q.data.rows f x u c := by
  rw [item,e.fixed h,e.rows]
  rfl

theorem updated (a : Archive E B G s t f q)
    (z : Roll.Roster (config G.matrix s) t T xs live) :
    Pending E B G s T f' q' (xs.filter live) := by
  refine ⟨e.rows.symm ▸ a.board,e.new,?_,?_,?_,?_⟩
  · intro W v
    rcases a.data.valid v with r|⟨x,u,c,h,rfl⟩
    · exact .inl (by rw [e.rows]; exact r)
    exact .inr ⟨x,u,c,e.slots h,(old_item e h c E).symm⟩
  · intro j u h
    rw [e.rows]
    exact a.data.original h
  · intro x u h out
    have h₀ : Read t x u := by
      unfold Read at h
      rw [z.positions] at h
      exact (VL.origin h).resolve_right (fun r => out r.2.1)
    obtain ⟨c,m⟩ := a.data.current h₀
    exact ⟨c,by rw [old_item e h₀]; exact m⟩
  intro u m W v id
  rcases a.data.valid v with ⟨j,_,_,i,rfl⟩|⟨x,w,_,h,rfl⟩
  · have p := Names.positive u
    change j+1 = E.bound + num u at id
    have := input_lt i
    rw [a.board.size] at id
    unfold Tree.capacity at id
    omega
  have eq : w = u := Names.injective (Nat.add_left_cancel id)
  subst w
  exact z.fresh (Change.ready e.old.directory.ok) u (List.mem_filter.mp m).1 _ (VL.member h)

theorem next (z : Roll.Roster (config G.matrix s) t T xs live)
    (m : u ∈ xs.filter live) : ∃ x, Read T x u ∧ ¬Read t x u := by
  let h := (config G.matrix s).height T u
  have b : u ∈ T.vl.bucket h := by
    rw [z.positions]
    exact VL.mem_push.mpr (.inr ⟨m,rfl⟩)
  obtain ⟨i,q⟩ := List.mem_iff_getElem?.mp b
  exact ⟨atSlot h i,q,fun p =>
    z.fresh (Change.ready e.old.directory.ok) u (List.mem_filter.mp m).1 _ (VL.member p)⟩

end GMP.Search.Arrive

/-!
# The no-past property gives strict release even on a current high day
-/

namespace GMP.Search.Arrive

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

structure Visible (E : District.Config) (t : Body n m) (C : Stall.Marks) : Prop where
  prior : ∀ ⦃i⦄, C.L i → ∃ x, Present t x ∧ Relay.name E.pitch x = i

theorem visible (p : Prefix E t C k i) : Visible E t C := by
  constructor
  intro i h
  obtain ⟨x,s,_,eq⟩ := (p i).mp h
  exact ⟨x,s,eq⟩

structure Date (E : District.Config) (t T : Body n m) (V : Calendar.Clock X)
    (hot : Bool) (k : ℕ) : Prop where
  seen : Visible E t V.C
  bound : V.d ≤ 2*k+1
  warm : hot = true → V.d < 2*k+1
  arrivals : Arrivals t T (fun r i => k < r ∧
    (hot = false → V.x < Relay.name E.pitch (atSlot r i)))

namespace Date
variable (d : Date E t T V hot k) (e : Move G s k t T f f' q q' o)
    (a : Archive E B G s t f q)
include d e a

theorem older (e₁ : Read T x u) (l : V.C.L (Relay.name E.pitch x)) : Read t x u := by
  obtain ⟨y,h,p⟩ := d.seen.prior l
  have same : y = x := by
    have g := congrArg (Relay.get E.pitch) p
    rw [Relay.get_name (a.small h),Relay.get_name (a.board.small e.new e₁.has)] at g
    exact g
  subst y
  obtain ⟨v,r⟩ := h.exists
  obtain rfl := e₁.unique (e.slots r)
  exact r

theorem timely (m : Read T x u) (fresh : ¬Read t x u) : Timely E G s T f' V hot x u := by
  obtain ⟨higher,cold⟩ := d.arrivals m fresh
  have day := d.bound
  refine ⟨m,fun on => fresh (d.older e a m on),fun h => ⟨cold h,by omega⟩,?_⟩
  intro y v r on hit
  have earlier := d.older e a r on
  have delay : 2*k+1 ≤ level x + level y :=
    le_of_not_gt (fun l => hit (e.safe m fresh earlier l))
  rcases lt_or_eq_of_le (day.trans delay) with p|p
  · exact .inl p
  have isCold : hot = false := Bool.eq_false_iff.mpr fun u => (d.warm u).not_ge (by omega)
  exact .inr ⟨p,isCold,cold isCold⟩

theorem timetable (z : Roll.Roster (config G.matrix s) t T xs live) :
    Timetable E G s T f' V hot (xs.filter live) := by
  intro u m
  obtain ⟨x,t,h⟩ := Arrive.next e z m
  exact ⟨x,d.timely e a t h⟩

end Date

end GMP.Search.Arrive

/-!
# All static and dynamic calendar entries fit in the reserved streams
-/

namespace GMP.Search.Arrive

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

def allowance (t : Body n m) := 1+2*m+n+(Routes.labels t).card

structure Ready (lib : GMP.Search.Desk.Library X) (E : District.Config)
    (B : District.Book) (V : Calendar.Clock X) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (t : Body n m) (f : Chart n m) (q : Change.Core) : Prop where
  archive : Archive E B G s t f q
  clock : Calendar.OK lib E B V
  space : B.clock ≤ allowance t

theorem allowance_le (e : E.pitch = Tree.capacity n m + 1) (t : Body n m) :
    allowance t ≤ Calendar.rooms E := by
  have h := Cuts.label_room n m t
  unfold allowance Calendar.rooms
  rw [e]
  unfold Tree.capacity at *
  omega

theorem updated_room (e : Move G s k t T f f' q q' o) :
    allowance T = allowance t + o.2.size := by
  rw [allowance,allowance,e.growth,← Nat.add_assoc]

theorem insert (a : Ready lib E B V G s t f q)
    (d : Date E t T V hot k) (e : Move G s k t T f f' q q' o) :
    ∃ B' V' c,
      Bindery.add lib hot (o.2,desk E B V q') = ((o.2,desk E B' V' q'),c) ∧
      Ready lib E B' V' G s T f' q' ∧
      Flow lib E B B' V V' hot o.2.size c (4+o.2.size*Bindery.rate lib E) := by
  obtain ⟨u,v,xs,live,h,roll⟩ := e.issue
  have z := h.roster e.old.directory.ok
  have room : B.clock+o.2.size ≤ allowance T := by
    rw [updated_room e]
    exact Nat.add_le_add_right a.space _
  have size : o.2.size = xs.length := by simp [roll,Roll.encode]
  have rs : B.clock+xs.length ≤ Calendar.rooms E := by
    rw [← size]
    exact room.trans (allowance_le a.archive.board.pitch T)
  obtain ⟨B',V',c,eq,y,w⟩ := enroll a.clock (updated e a.archive z) z.once
    (d.timetable e a.archive z) rs roll
  exact ⟨_,_,_,eq,⟨y,w.ok,w.count.trans room⟩,w⟩

end GMP.Search.Arrive

/-!
# The phase-specific release tests after a successful update
-/

namespace GMP.Search.Arrive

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

variable {J : Shelf JoinKey} {h : ℕ}

theorem lower (p : Prefix E t V.C k i) (today : V.d = Idle.date E k)
    (arr : Arrivals t T (fun a _ => a = k+1)) :
    Date E t T V true k := by
  unfold Idle.date at today
  refine ⟨visible p,by omega,fun _ => by omega,?_⟩
  intro a j u w e
  exact ⟨by rw [arr w e]; omega,by simp⟩

theorem upper (a : Archive E B G s t f q)
    (e : Move G s k t T f f' q q' o)
    (p : Prefix E t V.C (k+1) 0) (today : V.d = 2*k+1)
    (hi : k < level (Relay.get E.pitch V.x))
    (arr : Arrivals t T (fun i j => Relay.get E.pitch V.x < atSlot i j)) :
    Date E t T V false k := by
  refine ⟨visible p,today.le,by simp,?_⟩
  intro i j u w new
  have prior := arr w new
  have h := level_mono prior.le
  refine ⟨hi.trans_le h,fun _ => ?_⟩
  have wx : slot (atSlot i j) < E.pitch := a.board.small e.new (Read.has w)
  by_cases z : V.x = 0
  · rw [z]; exact Nat.succ_pos _
  have wp : slot (Relay.get E.pitch V.x) < E.pitch := Nat.mod_lt _ (Nat.zero_lt_of_lt wx)
  have step := (name_strict wp wx).mpr prior
  rw [Relay.name_get E.pitch z] at step
  exact step

theorem upper_first (w : Wind G s k t f E.pitch V.x J)
    (grown : (machine G.matrix s).Grown (valid G.matrix s) k t)
    (pos : J.1[J.2]? = some (joinKey h i j))
    (first : (Core.upperGrid G.matrix s k).First t (joinKey h i j))
    (done : (Core.upperGrid G.matrix s k).act (joinKey h i j) t = .done T) :
    k < level (Relay.get E.pitch V.x) ∧
    Arrivals t T (fun i j => Relay.get E.pitch V.x < atSlot i j) := by
  rw [w.arrival pos]
  exact ⟨first.1.1,higher_arrivals grown first done⟩

theorem later (d : Date E t T V hot k) (h : k ≤ l) (v : l ≤ k+1) (w : l = k+1 → i = 0) :
    Arrivals t T (fun a b => atSlot l i ≤ atSlot a b) := by
  intro a b u e n
  have t := (d.arrivals e n).1
  rw [Position.le_iff,level_slot,level_slot,slot_slot,slot_slot]
  by_cases z : l = k+1
  · have := w z
    omega
  omega

end GMP.Search.Arrive


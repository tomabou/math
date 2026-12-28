import GMP.Time.Search.Calendar
import GMP.Time.Search.Connectivity

/-!
# Reservations, replay and the first required local edge

Work on old positions may run ahead to the end of the day. The other
partition follows the scan order. A new position is inserted into both
at its actual turn. We prove that these local rules account for every
required contact, even when old output edges become redundant on replay.
-/

namespace GMP.Search

namespace MergeTree

/-- The edge joined two components between times t and t+1. -/
def Joined (T : MergeTree) (t x y : ℕ) : Prop :=
  ∃ v ∈ T.cells 0, v.Cross x y ∧ v.date = t+1

theorem Joined.connected {T : MergeTree} {t x y : ℕ} (h : T.Joined t x y) :
    T.Connected (t+1) x y := by
  obtain ⟨v,hv,cross,date⟩ := h
  exact .inr ⟨v,hv,cross.1,cross.2.1,date.le⟩

end MergeTree

namespace LocalGraph

variable {T U : MergeTree} {G : LocalGraph T} (C : G.Calendar)

/-- Every active join is an actual graph edge at its clock tick.
Future joins used to complete the analysis tree are immaterial. -/
def Bridges (G : LocalGraph T) (U : MergeTree) (clock : ℕ → ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ v ∈ U.cells 0, v.date ≤ t → ∃ a b,
    v.Cross a b ∧ G.edge a b ∧ v.date = clock a b + 1

/-- A reservation already exists, and need not have been created at
the current checkpoint. -/
def Reserved (S : Finset Reservation) (t x y : ℕ) : Prop :=
  ∃ e ∈ S, e.x = x ∧ e.y = y ∧ e.issued ≤ t

/-- A prefix of the two copies of one local partition. The advance
copy uses the times work, the replay copy the times scan. Their orders
and the deferral of newly arriving high vertices are in Calendar.
A prefix can end partway through a day. -/
structure Replay (U : MergeTree) where
  bounded : G.Bounded
  valid : U.Valid
  copies : U.count = T.count
  horizon : ℕ
  check : ℕ → Prop
  checkpoint : ∀ ⦃x y⦄, G.edge x y → C.work x y < horizon → C.old x y → check (C.work x y)
  work_edges : G.Bridges T C.work horizon
  scan_edges : ∀ ⦃x y⦄, G.edge x y → C.work x y < horizon → ¬C.old x y →
    G.Bridges U C.scan (C.scan x y)
  /-- An old edge is processed if due, reserved and still external. -/
  old_step : ∀ ⦃x y⦄, G.edge x y → C.work x y < horizon → C.old x y →
    Reserved (G.log check horizon) (C.work x y) x y → ¬T.Connected (C.work x y) x y →
    T.Joined (C.work x y) x y
  /-- In the scan copy, join the first neighbor of each distinct
  component at a new high turn. -/
  new_step : ∀ ⦃x y⦄, G.edge x y → C.work x y < horizon → ¬C.old x y →
    ¬U.Connected (C.scan x y) x y → U.Joined (C.scan x y) x y
  /-- The same new unions are also submitted to the advance copy.
  A union may be redundant there. -/
  sync : ∀ ⦃x y⦄, G.edge x y → C.work x y < horizon → ¬C.old x y →
    U.Joined (C.scan x y) x y → T.Connected (C.work x y + 1) x y

namespace Replay

variable {C} (P : Replay C U) {x y : ℕ}

/-- Only old joins in the first partition and new joins in the
second partition emit candidates. -/
def Candidate (x y : ℕ) : Prop :=
  G.edge x y ∧ C.work x y < P.horizon ∧
    ((C.old x y ∧ T.Joined (C.work x y) x y) ∨
     (¬C.old x y ∧ U.Joined (C.scan x y) x y))

/-- Earlier work has made the current old edge a mutual minimum if
it is not yet internal. -/
private theorem ready_pair (e : G.edge x y) (old : C.old x y)
    (live : ¬T.Connected (C.work x y) x y)
    (prior : ∀ ⦃a b⦄, G.edge a b → C.work a b < C.work x y →
      T.Connected (C.work x y) a b) : G.Mutual (C.work x y) x y := by
  refine ⟨⟨e,(C.present e).1,(C.present e).2,live⟩,?_,?_⟩
  · intro b hb
    apply le_of_not_gt
    intro lt
    have before : C.rank x b < C.rank x y := priority_strictMono_right _ (C.lo hb.1 e lt)
    exact hb.2.2.2 (prior hb.1 (C.before_available e hb.1 old hb.2.1 before))
  · intro a ha
    apply le_of_not_gt
    intro lt
    have before : C.rank a y < C.rank x y := priority_strictMono_left _ (C.hi ha.1 e lt)
    exact ha.2.2.2 (prior ha.1 (C.before_available e ha.1 old ha.2.1 before))

private theorem old_join (e : G.edge x y) (due : C.work x y < P.horizon)
    (old : C.old x y) (live : ¬T.Connected (C.work x y) x y)
    (prior : ∀ ⦃a b⦄, G.edge a b → C.work a b < C.work x y →
      T.Connected (C.work x y) a b) : T.Joined (C.work x y) x y := by
  have m := ready_pair e old live prior
  exact P.old_step e due old (m.reserved P.bounded (P.checkpoint e due old) due.le) live

/-- After the advance clock passes an edge, its ends are in the same
component. This statement is derived by induction, with no condition on
which earlier edges were output at old turns. -/
theorem connected {x y : ℕ} (e : G.edge x y) (due : C.work x y < P.horizon) :
    T.Connected (C.work x y + 1) x y := by
  have prior : ∀ ⦃a b⦄, G.edge a b → C.work a b < C.work x y →
      T.Connected (C.work x y) a b := by
    intro a b f lt
    exact (connected f (lt.trans due)).mono lt
  by_cases old : C.old x y
  · by_cases live : T.Connected (C.work x y) x y
    · exact live.mono (Nat.le_succ _)
    exact (P.old_join e due old live prior).connected
  by_cases seen : U.Connected (C.scan x y) x y
  · apply MergeTree.Connected.mono (t := C.work x y) _ (Nat.le_succ _)
    apply seen.closure P.valid (MergeTree.equivalence G.valid (C.work x y))
    intro v hv hd
    obtain ⟨a,b,cross,f,atTime⟩ := P.scan_edges e due old v hv hd
    have lt : C.scan a b < C.scan x y := by omega
    exact ⟨a,b,cross,prior f (C.before_new e f old ((C.scan_lt f e).mp lt))⟩
  exact P.sync e due old (P.new_step e due old seen)

termination_by C.work x y

/-- Under an arbitrary equivalence relation, the first crossing edge
must be a candidate. Which partition witnesses this depends on the
birth of the high vertex. -/
theorem crossing {R : ℕ → ℕ → Prop} (eq : Equivalence R)
    (e : G.edge x y) (due : C.work x y < P.horizon)
    (prior : ∀ ⦃a b⦄, G.edge a b → C.rank a b < C.rank x y → R a b)
    (cross : ¬R x y) : P.Candidate x y := by
  refine ⟨e,due,?_⟩
  by_cases old : C.old x y
  · left
    refine ⟨old,P.old_join e due old ?_ ?_⟩
    · intro seen
      apply cross
      apply seen.closure G.valid eq
      intro v hv hd
      obtain ⟨a,b,bridge,f,atTime⟩ := P.work_edges v hv (hd.trans due.le)
      exact ⟨a,b,bridge,prior f (C.before_old e f old (by omega))⟩
    · intro a b f lt
      exact (P.connected f (lt.trans due)).mono lt
  right
  refine ⟨old,P.new_step e due old ?_⟩
  intro seen
  apply cross
  apply seen.closure P.valid eq
  intro v hv hd
  obtain ⟨a,b,bridge,f,atTime⟩ := P.scan_edges e due old v hv hd
  exact ⟨a,b,bridge,prior f ((C.scan_lt f e).mp (by omega))⟩

theorem first {B : Type*} {A : Contacts B}
    (physical : ∀ ⦃a b⦄, G.edge a b → A.edge (C.pos a) (C.pos b))
    (e : G.edge x y) (due : C.work x y < P.horizon)
    (first : A.First (C.pos x) (C.pos y)) : P.Candidate x y :=
  P.crossing (R := fun a b => A.block (C.pos a) = A.block (C.pos b))
    ⟨fun _ => rfl,fun h => h.symm,fun h g => h.trans g⟩ e due
    (fun _ _ f lt => first.earlier (physical f) lt) first.separate

/-- The count concerns all reservations, including cancelled ones.
True candidates have a smaller linear bound. -/
theorem reservation_count :
    (G.log P.check P.horizon).card ≤ 3 * (T.count * (Nat.log 2 T.count + 1)) :=
  G.log_bound _ _

end Replay
end LocalGraph
end GMP.Search

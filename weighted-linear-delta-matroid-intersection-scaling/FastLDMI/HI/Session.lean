import FastLDMI.HI.Bank

/-!
# Full loop invariant

Each mutation adds exactly one log item. Current blocks each contain
a real pair, and the number of log items plus the number of such
blocks is bounded by twice the number of discoveries. A clock tick
adds no item. These bounds supply finite loop fuel and a spare index.
-/
namespace FastLDMI.HI
open LDMI Finset Ledger

structure Session (T I R K : Type) where
  board : Board T I R K
  log : Ledger (V T I R)
  round : ℕ
  cursor : ℕ

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {z : Schedule T I R} {A : Mat (Axes T I) K} {S : Session T I R K}
    {C : Board T I R K} {H : Finset (V T I R)} {e a u : V T I R}

def Session.clock (S : Session T I R K) : Session T I R K :=
  ⟨S.board,tick S.log,S.round+1,0⟩

def Session.publish (S : Session T I R K) (C : Board T I R K) (u e : V T I R)
    (H : Finset (V T I R)) : Session T I R K :=
  ⟨C,add S.log H e,S.round,C.rank u⟩

def Paid (S : Session T I R K) := ∀ r ∈ S.log, r.live = true → 0 < r.weight

def Session.progress (S : Session T I R K) := S.round + S.log.length

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem Session.paid_clock (S : Session T I R K) : Paid S.clock := by
  intro r m
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
  simp [advance]; grind

variable [Field K] [Fintype T] [Fintype I] [Fintype R]

def Schedule.begin (z : Schedule T I R) (A : Mat (Axes T I) K) : Session T I R K :=
  ⟨z.initial A,[],0,0⟩

structure Good (z : Schedule T I R) (A : Mat (Axes T I) K) (S : Session T I R K) : Prop where
  trees : Canopy S.board S.round
  positive : Positive S.board
  small : ∀ i, S.board.rank i < Fintype.card (V T I R)
  log_ok : History S.board S.log S.round
  table : Store A S.board z.time
  dual : Safe S.board.matrix S.board.used (cuts S.log) (S.board.price S.log S.round) S.round
  window : Window S.board S.round S.cursor
  order : Prefix z S.board.used
  used : S.board.used.card ≤ S.log.length
  budget : S.log.length + S.board.heads.card ≤ 2*S.board.seen.card

theorem Schedule.good (z : Schedule T I R) (alt : Alt A) : Good z A (z.begin A) := by
  refine ⟨z.canopy alt,?_,orderOf_lt z.axis,z.history _,z.store alt,z.safe _,Window.start _,
    ?_,?_,?_⟩
  · simp [Positive,Schedule.begin,Schedule.initial]
  · simp [Prefix,Schedule.begin,Schedule.initial]
  · simp [Schedule.begin,Schedule.initial]
  · simp [Schedule.begin]

namespace Good
variable (g : Good z A S)
include g

theorem length : S.log.length ≤ 2 * Fintype.card I := by
  have := g.budget
  have := card_le_univ S.board.seen
  omega

theorem spare (room : 2 * Fintype.card I < Fintype.card R) :
    ∃ j ∉ S.board.used, z.take S.board.used = some j ∧ z.time j = S.board.used.card :=
  g.order.more ((g.used.trans g.length).trans_lt room)

theorem clock (done : Finished S.board S.round) : Good z A S.clock := by
  refine ⟨g.trees.next,g.positive,g.small,g.log_ok.tick,g.table,
    g.trees.finish g.log_ok.toAtlas done g.dual,done.next,g.order,?_,?_⟩
  · simpa [Session.clock,tick] using g.used
  · simpa [Session.clock,tick] using g.budget

theorem publish (step : Event S.board S.round C H e a)
    (act : Activated S.board C S.round u) (win : Window S.board S.round (S.board.rank u))
    (alloc : Allocation z S.board.used C.used) : Good z A (S.publish C u e H) := by
  refine ⟨step.canopy g.trees,step.positive g.trees g.positive,step.small,
    step.history_add g.trees g.log_ok,step.store g.table (orderOf_inj _) g.order.later,
    step.safe_add g.trees g.log_ok g.dual,step.restart act win,g.order.extend alloc,?_,?_⟩
  · simp only [Session.publish,add,List.length_cons,List.length_map]
    exact step.used_count.trans (Nat.succ_le_succ g.used)
  simp only [Session.publish,add,List.length_cons,List.length_map]
  have := step.counts
  have := g.budget
  omega

end Good
end FastLDMI.HI

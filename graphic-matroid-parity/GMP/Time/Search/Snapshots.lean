import GMP.Time.Search.Observed
import GMP.Time.Search.Stable

/-!
# Freezing the adjacent prefixes

An unsuccessful prefix is dated by its length. The partial round of
a successful prefix is dated by its numeric hit tag. Both snapshots
are read on the same date and use the same underlying rooted tree.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change GMP.Outer

variable {Z X Y : Type} {P : Plant Z X Y} {n m k j C b : ℕ}
    {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {A : Agenda P G s} {t u : Body n m} {x y : Node n m}

structure Archived (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : Body n m) (j k C b : ℕ) (r : Run Plant.Record) : Prop where
  input : r.1.1 = board G s
  snapshot : ∃ h : Frozen.Snapshot G s t j r.1.2.1, Lineage G.matrix s t h.code ∧
    Routes.Named r.1.2.1.paths t
  rows : r.1.2.1.rows = (boot (board G s)).1.2.2.data.rows
  tag : match (Reverse.execute G.matrix s (2*m+n) k).1 with
    | .done _ => r.1.2.2.1 = false
    | .hit _ day p q => r.1.2.2 = (true,day,num p,num q)
  cost : r.2 ≤ limit n m C b k

namespace Agenda.Funded

variable (h : A.Funded C) (size : Compact n m)
include h size

theorem missed (done : (Reverse.execute G.matrix s (2*m+n) j).1 = .done u) :
    Archived G s u j j C A.budget (P.record (j,j,board G s)) := by
  have a := h.observed size j
  obtain ⟨_,state⟩ := a.state
  rw [done] at state
  obtain ⟨rows,_,picture,cost⟩ := state.snapshot_done A.independent done
  rw [P.record_eq]
  exact ⟨a.input,picture,rows.trans a.rows,a.tag,a.cost cost⟩

theorem accepted (hit : (Reverse.execute G.matrix s (2*m+n) k).1 = .hit t j x y) :
    Archived G s t j k C A.budget (P.record (j,k,board G s)) := by
  have a := h.observed size k
  obtain ⟨_,state⟩ := a.state
  rw [hit] at state
  obtain ⟨rows,_,picture,cost⟩ := state.snapshot_hit A.independent hit
  rw [P.record_eq]
  exact ⟨a.input,picture,rows.trans a.rows,a.tag,a.cost cost⟩

end Agenda.Funded

structure PairOf (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : Body n m) (j : ℕ) (x y : Node n m) (r : Plant.Pair) : Prop where
  input : r.1 = board G s
  tag : r.2.2.2 = (true,j,num x,num y)
  rows : r.2.1.rows = r.2.2.1.rows
  final : Nonempty (Frozen.Snapshot G s t j r.2.2.1)
  initial : ∃ u, (Reverse.execute G.matrix s (2*m+n) j).1 = .done u ∧
    (∃ h : Frozen.Snapshot G s u j r.2.1, Lineage G.matrix s u h.code ∧
      Routes.Named r.2.1.paths u) ∧ FinalRound.Stable G s u t j r.2.1 r.2.2.1

theorem Agenda.Funded.both (h : A.Funded C) (size : Compact n m)
    (hit : (Reverse.execute G.matrix s (2*m+n) k).1 = .hit t j x y) :
    let r := P.both (j,board G s)
    PairOf G s t j x y r.1 ∧ (r.2 : ℝ) ≤ (8*C+54004)*Time.search n m j := by
  obtain ⟨_,endHit,u,done,_,_⟩ := FinalRound.before_hit A.independent hit
  have first := h.missed size done
  have last := h.accepted size endHit
  have tag := last.tag
  rw [endHit] at tag
  obtain ⟨a,prev⟩ := first.snapshot
  obtain ⟨b,_⟩ := last.snapshot
  have stable := FinalRound.stable a b done hit
  dsimp only
  rw [P.both_eq,first.input]
  exact ⟨⟨last.input,tag,first.rows.trans last.rows.symm,⟨b⟩,u,done,⟨a,prev⟩,stable⟩,
    size.span h.daily (size.double first.cost last.cost)⟩

end GMP.Search.Schedule

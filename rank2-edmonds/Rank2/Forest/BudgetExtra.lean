import Rank2.Forest.BudgetAccount

/-! The second boundary test. Equality of old and new component
supports is exactly the keep bit in the computed BFS snapshot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Epoch.Meter
open BudgetCode Bfs.Device Internal Transfer Space

variable {m p d n r : ℕ} {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {s : Lane m p} {e : Departure s}

open Link

def same (H : Draft.Shape e.flight.ledger) (i : s.Y.nodes) : Bool :=
  let root := (s.Y.forest.tree i).root
  (H.draft.snapshot.index (H.draft.snapshot.names root).root).keep

theorem same_iff (H : Draft.Shape e.flight.ledger) (i : s.Y.nodes) :
    same H i = true ↔ s.Y.forest.set i = H.draft.shape (H.draft.home i) := by
  let P := H.draft
  let r := P.home i
  have hh : P.shape r (s.Y.forest.tree i).root = true := P.legal.home_mem i
  have he := (P.snapshot.exact.area r _).mp hh
  unfold same
  dsimp only
  rw [he]
  refine ⟨fun ht => ?_,P.snapshot.kept _⟩
  have h := P.snapshot.same r ht
  have hi := s.Y.cover.unique (s.Y.forest.tree i).mem ((congrFun h _).trans hh)
  exact (congrArg s.Y.forest.set hi).trans h

def charge (H : Draft.Shape e.flight.ledger) (i : s.origin.nodes) : Code A Flag :=
  let j := s.tracks.whereAt i
  .cond (.flag (decide (i ∈ s.tracks.banked))) (.flag false)
    (.cond (.flag (decide (j ∈ e.flight.changes))) (.flag true) (.flag (!(same H j))))

theorem charge_ok (g : Gauge K) (x : A K) (H : Draft.Shape e.flight.ledger)
    (i : s.origin.nodes) :
    Meets ((charge H i).run (height g) x) (decide (i ∈ extras H)) 5 0 := by
  have he : decide (i ∈ extras H) =
      (if decide (i ∈ s.tracks.banked) then false else
        if decide (s.tracks.whereAt i ∈ e.flight.changes) then true else
          !(same H (s.tracks.whereAt i))) := by
    apply Bool.eq_iff_iff.mpr
    by_cases hb : i ∈ s.tracks.banked <;>
      by_cases hc : s.tracks.whereAt i ∈ e.flight.changes <;>
        simp [extras,Tracks.extra,Tracks.extras,Tracks.stays,hb,hc,← same_iff H _]
  rw [he]
  exact choose_ok (a:=1) (b:=1) ⟨rfl,le_rfl,le_rfl⟩ ⟨rfl,le_rfl,le_rfl⟩
    (choose_ok (a:=1) (b:=1) (c:=1) ⟨rfl,le_rfl,le_rfl⟩ ⟨rfl,le_rfl,le_rfl⟩ ⟨rfl,le_rfl,le_rfl⟩)

def second (H : Draft.Shape e.flight.ledger) (b : ℕ) : Code A Flag :=
  .le (.plus (.plus (.number s.spent) (scale (support e.flight.scope) 2))
    (tally (charge H))) (.number b)

theorem second_ok (g : Gauge K) (x : A K) (H : Draft.Shape e.flight.ledger) (b : ℕ) :
    Meets ((second H b).run (height g) x)
      (decide (s.spent+2*e.size+(extras H).card ≤ b)) (price m-1) 0 := by
  have h := tallied (charge_ok g x H)
  rw [show Charge.number (fun i => decide (i ∈ extras H)) = (extras H).card
    by simp [Charge.number]] at h
  refine (BudgetCode.le (plus (plus (numeral g x s.spent)
    (scaled (support_ok g x e.flight.scope) 2)) h) (numeral g x b)).weaken ?_ le_rfl
  have hi := size_nodes s.origin
  unfold price levels width
  generalize Nat.log 2 (1+m) = k
  ring_nf
  omega

end Epoch.Meter
end Rank2.Forest

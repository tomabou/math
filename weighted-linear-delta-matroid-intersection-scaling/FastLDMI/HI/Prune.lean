import FastLDMI.HI.Search

/-!
# Dropping zero-length cuts

Only positive lengths define distinct time levels in the frozen
table. Removing the remaining log entries preserves every charge,
containment total, and pairwise cut distance.
-/
namespace FastLDMI.HI
open LDMI Finset Ledger

def prune {U : Type} (L : CutList U) : CutList U := L.filter (fun e => 0 < e.2)

namespace prune
variable {U : Type} {e : Finset U × ℕ} {L : CutList U}

theorem mem : e ∈ prune L ↔ e ∈ L ∧ 0 < e.2 := by simp [prune]

theorem original {L : Ledger U} (h : e ∈ prune (cuts L)) :
    ∃ r ∈ L, (r.zone,r.weight) = e := (membership L).mp (mem.mp h).1

theorem sum (f : Finset U × ℕ → ℤ) (zero : ∀ s, f (s,0) = 0) (L : CutList U) :
    ((prune L).map f).sum = (L.map f).sum := by
  unfold prune
  induction L with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨s,_|m⟩
    · simp [zero,ih]
    simp [ih]

variable [DecidableEq U]

theorem dist (L : CutList U) (x y : U) :
    CutList.dist (prune L) x y = CutList.dist L x y :=
  sum (fun e => if x ∈ e.1 ↔ y ∈ e.1 then 0 else e.2) (by simp) L

theorem charge_eq (L : CutList U) (x : U) : charge (prune L) x = charge L x :=
  sum (fun e => if x ∈ e.1 then e.2 else 0) (by simp) L

theorem cover_eq (L : CutList U) (s : Finset U) : cover (prune L) s = cover L s :=
  sum (fun e => if s ⊆ e.1 then e.2 else 0) (by simp) L

end prune

namespace Session
variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] (S : Session T I R K)

def freeze : Frozen T I R K where
  A := S.board.matrix
  used := S.board.used
  cuts := prune (cuts S.log)
  p := S.board.price S.log S.round

theorem level (x : V T I R) :
    S.freeze.level S.round x = S.board.base S.round x + S.round := by
  change S.board.price _ _ _ + ((S.round : ℤ) - charge (prune (cuts S.log)) x) = _
  rw [prune.charge_eq,Board.price]
  omega

theorem assigned {x : V T I R} (h : x ∈ S.board.assigned) :
    S.freeze.level S.round x = 2 * (S.board.level x : ℤ) := by
  rw [S.level,Board.base_label h]
  omega

theorem atCut (s : Finset (V T I R)) :
    S.freeze.atCut S.round s = date S.log S.round s := by
  change (S.round : ℤ) - cover (prune (cuts S.log)) s = _
  rw [prune.cover_eq,date]

end Session
end FastLDMI.HI

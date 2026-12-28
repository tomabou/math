import GMP.Panels.RealSurvey

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

open Commit

namespace Day

variable {P} {bits : Array Bool} {Z : Positions (Row n m)} (Y : P.Day Z)
include Y

theorem at_center :
    ¬h.same (Z (k+1)).1 (Z (k+1)).2 := by
  obtain ⟨a,b,c,j,k⟩ := Y.meeting
  intro eq
  have peers : h.same a b := j.trans (eq.trans k.symm)
  have down := (same_descend peers).mp (centre_descending c)
  exact Bool.false_ne_true (down.2.symm.trans (h.central_left c).2.1)

theorem at_rank (bound : i ≤ k+1) : ¬h.same (Z i).1 (Z i).2 := by
  intro eq
  by_cases last : i = k+1
  · subst i
    exact Y.at_center eq
  obtain ⟨left,right⟩ := Y.current bound
  have mem := (P.peers_mem left.1).mpr ⟨eq,right.1⟩
  by_cases high : 3 ≤ (h.word (Z i).1).kind
  · have same (b : Bool) (side : b = true ↔ descends h (Z i).1) :=
      (P.fixed_entry left.1 high (P.peers_self _) b side).trans
        (P.fixed_entry left.1 high mem b side).symm
    by_cases down : descends h (Z i).1
    · have fixed : P.physical.A (h.realToken (Z i).1) = P.physical.A (h.realToken (Z i).2) :=
        same true (by simp [down])
      cases i with
      | zero => exact ((Nat.ne_of_gt (h.shell_rank high)) left.2)
      | succ d =>
        have c := Y.track.minor d bound
        simp [UMP.Root.Cross,Commit.full,both,fixed,mul_comm] at c
    have fixed : ∀ x, P.physical.A x (h.realToken (Z i).1) = P.physical.A x (h.realToken (Z i).2) :=
      congrFun (same false (by simp [down]))
    have c := Y.track.minor i (bound.lt_of_ne last)
    simp [UMP.Root.Cross,Commit.full,both,fixed] at c
  rw [P.peers_single (Nat.lt_of_not_ge high),mem_singleton] at mem
  have c := Y.track.minor i (bound.lt_of_ne last)
  simp [UMP.Root.Cross,Commit.full,both,mem] at c

end Day
end Scene

end GMP.Panels.FrozenChart

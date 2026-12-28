import GMP.Panels.Balance
import GMP.Panels.Forced

/-!
# One index interval for an arbitrary stack of rectangles

A board records entries only between consecutive levels. All other
entries are mathematically zero and need no storage. A route lists
lower pairs along a descent. The same global row interval and global
color interval can be used throughout a sweep.
-/

namespace GMP.Panels

open UMP.Root

variable {R : Type} {u : Front R} {c d : R → Bit} {i j a b : R}

theorem Cross.swap_columns (g : Cross c d a b) : Cross d c a b := by
  unfold Cross at *
  rwa [mul_comm (d a),mul_comm (d b),ne_comm]

theorem Cross.hits (g : Cross c d a b) (ha : u.keep a = true) (hb : u.keep b = true) :
    u.Hit c ∧ u.Hit d := by
  constructor
  · by_cases h : c a = 0
    · exact ⟨b,hb,fun hb => g (by rw [h,hb,zero_mul,zero_mul])⟩
    · exact ⟨a,ha,h⟩
  · by_cases h : d a = 0
    · exact ⟨b,hb,fun hb => g (by rw [h,hb,mul_zero,mul_zero])⟩
    · exact ⟨a,ha,h⟩

theorem Cross.unrelated (g : Cross c d a b) (req : u.Request a b) : ¬ Related u c d := by
  obtain ⟨ha,hb,ne⟩ := req
  rintro (same|⟨D,hc,hd⟩)
  · exact g (by rw [same _ ha,same _ hb,mul_comm])
  · exact ne ((g.left.elim (hc _ ha) (hd _ ha)).trans
      (g.flip.left.elim (hc _ hb) (hd _ hb)).symm)

theorem Front.Request.reverse (req : u.Request i j) : u.Request j i :=
  ⟨req.2.1,req.1,req.2.2.symm⟩

structure Board (R : Type) where
  level : R → ℕ
  source : R → Bool
  A : Table R R
  adjacent : ∀ i a, A i a ≠ 0 → level i = level a + 1
  root : R → R → Prop
  root_level : ∀ i j, root i j → level i = level j
  forced : R → R → Prop

namespace Board

variable {B : Board R} {xs : List (R × R)}

/-- A positive minor at each level, ending in a pair of active sources. -/
inductive Route (B : Board R) : R → R → List (R × R) → Prop where
  | leaf {i j : R} (left : B.level i = 0) (right : B.level j = 0)
      (hi : B.source i = true) (hj : B.source j = true) (diff : i ≠ j) : Route B i j []
  | up {i j a b : R} {xs : List (R × R)} (cross : Cross (B.A i) (B.A j) a b)
      (tail : Route B a b xs) : Route B i j ((a,b)::xs)

def Possible (B : Board R) (i j : R) := ∃ xs, B.Route i j xs

/-- Reachability requires only the upper part of a descent. -/
inductive Reach (B : Board R) : R → R → Prop where
  | root {i j : R} (h : B.root i j) : Reach B i j
  | down {i j a b : R} (old : Reach B i j) (cross : Cross (B.A i) (B.A j) a b) : Reach B a b

theorem row_level (eq : B.level i = B.level j) (g : Incident (B.A i) (B.A j) a) :
    B.level i = B.level a + 1 :=
  g.elim (B.adjacent _ _) (fun h => eq.trans (B.adjacent _ _ h))

theorem column_level (eq : B.level a = B.level b) (g : Cross (B.A i) (B.A j) a b) :
    B.level i = B.level a + 1 := by
  by_cases na : B.A i a = 0
  · have nb : B.A i b ≠ 0 := fun h => g (by rw [h,na,zero_mul,zero_mul])
    rw [eq]
    exact B.adjacent _ _ nb
  exact B.adjacent _ _ na

theorem Reach.level (h : B.Reach i j) : B.level i = B.level j := by
  induction h with
  | root h => exact B.root_level _ _ h
  | down _ cross ih =>
    exact Nat.succ.inj ((row_level ih cross.left).symm.trans (row_level ih cross.flip.left))

theorem Route.length (h : B.Route i j xs) : B.level i = xs.length ∧ B.level j = xs.length := by
  induction h with
  | leaf l r => exact ⟨l,r⟩
  | up cross _ ih =>
    have eq := ih.1.trans ih.2.symm
    rw [List.length_cons,← ih.1]
    exact ⟨column_level eq cross,column_level eq (Cross.swap_columns cross)⟩

theorem Route.reverse (h : B.Route i j xs) : B.Route j i xs := by
  cases h with
  | leaf l r hi hj diff => exact .leaf r l hj hi diff.symm
  | up cross tail => exact .up (Cross.swap_columns cross) tail

theorem Route.distinct (h : B.Route i j xs) : i ≠ j := by
  cases h with
  | leaf _ _ _ _ diff => exact diff
  | up cross _ => exact fun e => cross (by rw [e,mul_comm])

end Board
end GMP.Panels

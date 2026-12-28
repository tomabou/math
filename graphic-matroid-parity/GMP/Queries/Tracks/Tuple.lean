import GMP.Queries.Tracks.Point

/-!
# Rank translation of a fixed number of tokens

Each invocation uses one owned history, including when both children
ask for the same token.
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}

def both {X : Type} (p : Data × ℕ × X → Run (Data × X)) (z : Data × ℕ × X × X) :=
  Cost.bind (frame p ((z.2.1,z.2.2.2),z.1,z.2.1,z.2.2.1)) fun u =>
  Cost.bind (frame p (u.2.2,u.2.1,u.1.1,u.1.2)) fun v =>
  ret (v.2.1,v.1,v.2.2)

def ranks : (d : ℕ) → Ask d → Run (Data × Tuple d)
  | 0 => point
  | d+1 => both (ranks d)

def applyRanks (f : ℕ → ℕ) : (d : ℕ) → Tuple d → Tuple d
  | 0, y => f y
  | d+1, y => (applyRanks f d y.1,applyRanks f d y.2)

def price : ℕ → ℕ → ℕ
  | 0, c => c+5
  | d+1, c => 2*price d c+2

theorem both_checked {X : Type} {p : Data × ℕ × X → Run (Data × X)}
    (e : Checked Bit p) : Checked Bit (both p) := by
  unfold both
  certify_cost

theorem ranks_checked (d : ℕ) : Checked Bit (ranks d) := by
  induction d with
  | zero => exact point_checked
  | succ d ih => exact both_checked ih

theorem ranks_spec (e : Snapshot G Q bits t rot s a D) (hi : i ≤ t) (d : ℕ) (y : Tuple d) :
    Port.result (ranks d (D,i,y)) D (applyRanks (rank (room n m) (a i)) d y)
      (price d (travelCost bits)) := by
  induction d with
  | zero => exact point_spec e hi y
  | succ d ih =>
    have l := ih y.1
    have r := ih y.2
    simp only [Port.result,ranks,both,Cost.bind,ret,applyRanks,frame,l.1,r.1,price]
    have := l.2
    have := r.2
    exact ⟨rfl,by omega⟩

theorem apply_tokens (f : ℕ → ℕ) (d : ℕ) (y : Tuple d) :
    tokens d (applyRanks f d y) = (tokens d y).map f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tokens d (applyRanks f d y.1) ++ tokens d (applyRanks f d y.2) =
      (tokens d y.1 ++ tokens d y.2).map f
    rw [ih,ih,List.map_append]

theorem apply_valid {f : ℕ → ℕ} {y : Tuple d} (ok : Within d y L) :
    tokens d (applyRanks (rank L f) d y) = (tokens d y).map f := by
  rw [apply_tokens]
  exact List.map_congr_left (fun x hx => ite_eq_left (ok _ hx))

theorem apply_bound {f : ℕ → ℕ} {y : Tuple d} (ok : Within d y L)
    (lt : ∀ x, x < L → f x < L) : Within d (applyRanks f d y) L := by
  intro x hx
  rw [apply_tokens] at hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  exact lt u (ok _ hu)

theorem price_mono (d : ℕ) (h : i ≤ j) : price d i ≤ price d j := by
  induction d <;> simp only [price] <;> omega

theorem price_poly {p : ℕ → ℕ} (h : Poly p) (d : ℕ) :
    Poly (fun w => price d (p w)) := by
  induction d with
  | zero => exact h.add (Poly.const 5)
  | succ d ih => exact ((Poly.const 2).mul ih).add (Poly.const 2)

theorem travel_poly : Poly travelCost :=
  ((Poly.const 8).add ((Poly.const 3).mul Poly.arg)).add
    ((Poly.arg.add (Poly.const 1)).mul ((Poly.const 58).add ((Poly.const 12).mul Poly.arg)))

theorem travel_mono (h : i ≤ j) : travelCost i ≤ travelCost j := by
  unfold travelCost
  gcongr

end GMP.Queries.Tracks

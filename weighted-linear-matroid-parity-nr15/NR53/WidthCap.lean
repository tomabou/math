import NR53.FloorTable
import NR53.ApplyMove

/-! A finite cap sufficient even on a tree with no edges. It is
computed from the original tables, before probing any endpoint. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Locations
open Finset Wedge Skew Skew.Hubs Ordinary
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p}
  {w : Fin p → ℤ} {D : Prices r e} {G : Locations r e v}
  {B J : Selection p} {S T : Selection r} {k : Fin v} {d : ℕ}
  {b : Fin v → ℕ} {f : ↥S → ℤ}

def mass {n : ℕ} (w : Fin n → ℤ) := ∑ i, (w i).natAbs
def ceiling (w : Fin p → ℤ) (D : Prices r e) :=
  1 + mass w + mass D.price + ∑ i, D.len i

theorem cost_limit (w : Fin p → ℤ) (J : Selection p) :
    -(mass w:ℤ) ≤ cost w J ∧ cost w J ≤ (mass w:ℤ) := by
  have y : |cost w J| ≤ (mass w:ℤ) := by
    refine (abs_sum_le_sum_abs _ J).trans ?_
    have h := sum_le_sum_of_subset_of_nonneg (f := fun i => |w i|)
      (subset_univ J) (fun _ _ _ => abs_nonneg _)
    simpa [mass] using h
  exact abs_le.mp y

theorem Critical.greatest (a : G.Critical A w D B S k d) {t : ℕ}
    (u : G.Room A w D B S k t) : t ≤ d := by
  rcases a.event with ⟨i,h,rfl⟩|⟨J,T,v,m⟩
  · exact u.1 i h
  · have := u.2 J T v
    omega

theorem Critical.cap (a : G.Critical A w D B S k d) : d ≤ ceiling w D := by
  unfold ceiling
  rcases a.event with ⟨i,_,rfl⟩|⟨J,T,v,m⟩
  · have u := single_le_sum (s := univ) (f := D.len) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · rw [slack_formula v.aug.2.1] at m
    have u := cost_limit w J
    have h := cost_limit w B
    have t := cost_limit D.price (S \ T)
    omega

structure Caps (G : Locations r e v) (D : Prices r e) (S : Selection r)
    (M : ℕ) (b : Fin v → ℕ) : Prop where
  valid : ∀ k, b k ≤ M
  short : ∀ k i, i ∈ G.star k → b k ≤ D.len i
  selected : ∀ k ∉ G.pick S, b k = 0
  best : ∀ k ∈ G.pick S, ∀ t, t ≤ M → (∀ i ∈ G.star k, t ≤ D.len i) → t ≤ b k

variable {M : ℕ}
theorem Caps.legal (z : G.Caps D S M b) (g : G.Fits D) : G.Legal D b := by
  apply g.legal _ z.short
  intro k l a c
  exact Sites.sameColor (x := G.nodes S) (t := S.card)
    (by by_contra q; exact (Nat.ne_of_gt a) (z.selected k q))
    (by by_contra q; exact (Nat.ne_of_gt c) (z.selected l q))

theorem Limits.correct {x : Limits} (y : Maps x G S b f)
    (g : G.Fits D) (h : Feasible A w D B S) (z : G.Caps D S (ceiling w D) b)
    (a : Gaps A w (G.move D b) B S f)
    (u : G.Critical A w D B S k d) (q : k ∈ G.pick S) : x.values k.val = d := by
  have l : d ≤ x.values k.val := (Limits.rows_iff y u.pos).mpr
    ((floor_iff g h (z.legal g) a).mpr ⟨z.best _ q d u.cap u.room.1,u.room⟩)
  have m := (Limits.rows_iff y (k := k) (u.pos.trans_le l)).mp le_rfl
  exact le_antisymm (u.greatest ((floor_iff g h (z.legal g) a).mp m).2) l

end NR53.Locations

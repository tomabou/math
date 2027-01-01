import FastLDMI.Window.Factor

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {P d e : Finset V} {b u v : V ⊕ V → K}

namespace Roster
variable {R : Roster V K} {a : Option V} {n : ℕ}
  (p : R.Ready D)

structure Front (R : Roster V K) (D : Data V K) (b : V ⊕ V → K) (a : Option V) :
    Prop where
  pos : 0 < R.rank a
  seen : place D (R.border D a) ⬝ᵥ b ≠ 0
  early : ∀ k, 0 < R.rank k → place D (R.border D k) ⬝ᵥ b ≠ 0 → R.rank a ≤ R.rank k

omit [DecidableEq V] in
theorem first (q : R.before i (R.rank a)) (l : 0 < R.rank a)
    (z : place D (R.border D a) ⬝ᵥ b ≠ 0) :
    ∃ x, R.Front D b x ∧ R.before i (R.rank x) := by
  classical
  let t := univ.filter fun k => 0 < R.rank k ∧ place D (R.border D k) ⬝ᵥ b ≠ 0
  have m : a ∈ t := mem_filter.mpr ⟨mem_univ _,l,z⟩
  obtain ⟨x,h,e⟩ := exists_min_image t R.rank ⟨a,m⟩
  have y := (mem_filter.mp h).2
  exact ⟨x,⟨y.1,y.2,fun _ s o => e _ (mem_filter.mpr ⟨mem_univ _,s,o⟩)⟩,
    fun j v u => (e _ m).trans_lt (q j v u)⟩

namespace Ready
include p

omit [DecidableEq V] in
theorem absent (t : R.Front D b (some j)) : place D D.c ⬝ᵥ b = 0 := by
  by_contra e
  have l := t.early none Nat.zero_lt_one e
  exact (p.real j t.pos).not_ge l

omit [DecidableEq V] in
theorem predecessor (h : R.active i) (m : R.within D i d)
    (l : Link (table D) (R.cold D) (twins d) (place D (R.read i)) b)
    (r : R.earlier D e (R.stamp j)) (q : R.before i (R.stamp j))
    (w : Supp (twins e) u) (t : R.Front D b (some j)) :
    u ⬝ᵥ table D *ᵥ b = (place D (R.edge j) ⬝ᵥ b) * (place D (R.read j) ⬝ᵥ u) := by
  rw [p.block h m l.pos l.dark r q w,sum_eq_single j]
  · exact mul_comm _ _
  · intro k _ ne
    by_cases z : place D (R.edge k) ⬝ᵥ b = 0
    · exact mul_eq_zero_of_right _ z
    rw [p.later r w (j := k) (fun a o => ne (p.key _ _ a
      (le_antisymm o (t.early (some k) a z)))),zero_mul]
  simp

end Ready

end Roster

end
end FastLDMI.Gliding

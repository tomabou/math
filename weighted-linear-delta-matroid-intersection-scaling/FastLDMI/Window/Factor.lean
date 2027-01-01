import FastLDMI.Window.Layer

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

namespace Ready
include p

omit [DecidableEq V] in
theorem row (h : R.active i) (m : R.within D i d) (s : Supp (twins d) v)
    (e : place D (R.read i) ⬝ᵥ v = 0) {t : V ⊕ V} (z : R.root (pointer D.hub t) ≠ R.root i) :
    (table D *ᵥ v) t =
      ∑ j, place D (R.read j) t * (place D (R.edge j) ⬝ᵥ v) := by
  have k :
      (table D *ᵥ v) t =
      (∑ j, place D (R.read j) t * (place D (R.edge j) ⬝ᵥ v)) +
        D.B (pointer D.hub t) i * (place D (R.read i) ⬝ᵥ v) := by
    simp only [mulVec,dotProduct,mul_sum]
    rw [sum_comm,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases w : x ∈ twins d
    · change D.B (pointer D.hub t) (pointer D.hub x) * v x = _
      rw [p.factor i h _ (m x w) _ z,add_mul,sum_mul]
      simp only [place,Function.comp_apply,mul_assoc]
    simp [s _ w]
  rwa [e,mul_zero,add_zero] at k

omit [DecidableEq V] in
theorem block (h : R.active i) (m : R.within D i d) (s : Supp (twins d) v)
    (z : place D (R.read i) ⬝ᵥ v = 0) (r : R.earlier D e n) (q : R.before i n)
    (w : Supp (twins e) u) :
    u ⬝ᵥ table D *ᵥ v =
      ∑ j, (place D (R.read j) ⬝ᵥ u) * (place D (R.edge j) ⬝ᵥ v) := by
  change (∑ t, u t * (table D *ᵥ v) t) =
    ∑ j, (∑ t, place D (R.read j) t * u t) * (place D (R.edge j) ⬝ᵥ v)
  conv => rhs; simp only [sum_mul]; rw [sum_comm]
  apply sum_congr rfl
  intro t _
  by_cases a : t ∈ twins e
  · rw [p.row h m s z (p.earlier_out r q t a),mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  simp [w _ a]

omit [DecidableEq V] in
theorem quiet (h : R.active i) (m : R.within D i d) (s : Supp (twins d) v)
    (z : place D (R.read i) ⬝ᵥ v = 0) (r : R.earlier D e n) (q : R.before i n)
    (w : Supp (twins e) u) (k : R.cold D u) : u ⬝ᵥ table D *ᵥ v = 0 := by
  rw [p.block h m s z r q w]
  exact sum_eq_zero fun j _ => by rw [k j,zero_mul]

end Ready

end Roster

end
end FastLDMI.Gliding

import NR53.StayLeaf

/-! One maximal step maintains the shape and preserves all fees.
No choice of a witness is needed by the numerical program. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge
namespace Guide
variable (g : Guide E)
variable {P : H → FamilyOut F I} {s : I → ℤ} {z : I → F}
  {w b : ℤ} {x y : Ext F (I → F)}

def outputs (h : Alt B) (p s : I → ℤ) (t : ℕ) (P : H → FamilyOut F I) :=
  fun a => g.grow a h p s t P

theorem shape_step (h : Alt B) (r : Shape R p s P)
    (o : ∀ i, s i % 2 = 1) (l : 0 < t)
    (m : Wedge.Compatible p s (matrixForm h) (matrixForm D.form))
    (d : ∃ q : ℤ × ℤ, ∀ i, D.c i ≠ 0 → (p i,s i) = q) :
    Shape (g.clusters B c h) (g.advance p t) s (g.outputs h p s t P) := by
  constructor
  · intro a
    rw [leaves_set,outputs,grow]
    split
    next f => exact g.born_real a h r f o l m d
    · exact leaf_exposed o
  · intro a
    rw [outputs,grow]
    split
    · exact g.born_place a h r
    · exact leaf_place (L := {i | g.toHead i = a}) (j := a.val) (g.held a)

theorem same_costs (h : Alt B) (r : Shape R p s P) (v : Plain E p s P)
    (o : ∀ i, s i % 2 = 1) (d : NoInside R B) (c z : I → F) (t : ℕ) :
    Costs (Join (g.outputs h p s t P) Set.univ) (matrixForm (g.outside_alt h))
      (g.pullRow c) (g.pullRow z) = Costs (Join P Set.univ) (matrixForm h) c z := by
  apply g.costs h c z r.place (r.central o)
  intro a
  by_cases f : E.full (R.ofAxis a.val)
  · rw [outputs,grow,ite_eq_left f]
    exact g.born_related a h r f
  · exact g.leaf_related a h d v t f

theorem simple_after {V : Type} [Fintype V] {N : Family F I V}
    {S : Hubs N g.Heads} (A : S.Resolution) (h : Alt B)
    (f : Arrives g.stage S) (b : ∀ i, S.ofAxis i = g.toHead i)
    (e : ∀ a, S.hub a = a.val) :
    Plain A (g.advance p t) s (g.outputs h p s t P) := by
  intro a m
  have q : ¬ A.full (S.ofAxis a.val) := by rw [b,g.held]; exact m
  have u : ¬ E.full (R.ofAxis a.val) := fun j =>
    (f.level q).1.ne ((g.hot _).mpr j)
  rw [outputs,grow,ite_eq_right u,leaves,e,funext b]

end Guide
end NR53.Skew.Hubs

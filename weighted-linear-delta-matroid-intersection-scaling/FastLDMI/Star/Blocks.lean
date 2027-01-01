import FastLDMI.Star.Restriction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The block diagonal map

We use the diagonal block of M on each full component and the
identity at all other stars. This map is regular at zero parameters.
-/
open Matrix LDMI Finset
open scoped Matrix Classical
namespace FastLDMI.Star.System
noncomputable section
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {S : System V F} {i j k : V} {u v : V → F}

theorem split_all (S : System V F) (v : V → F) {P : (V → F) → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (part : ∀ i, P (S.pr i v)) : P v := by
  suffices h : ∀ (s : Finset V) (u : V → F), Supp s u → (∀ i, P (S.pr i u)) → P u from
    h univ v (fun _ r => (r (mem_univ _)).elim) part
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u hu _
    rw [show u = 0 from funext (fun j => hu j (by simp))]
    exact zero
  | @insert i s _ ih =>
    intro u hu h
    let r := u - S.pr i u
    have supp : Supp s r := by
      intro j hj
      by_cases e : i = j
      · subst i; simp [r]
      · have z := hu j (by simp [hj,Ne.symm e])
        simp [r,pr,z]
    have a : ∀ j, P (S.pr j r) := by
      intro j
      by_cases g : S.Near i j
      · rw [← g.pr]
        simpa only [r,pr_sub,pr_pr,sub_self] using zero
      · have f : S.pr j r = S.pr j u := by
          apply pr_congr
          intro k k'
          have z : ¬S.Near i k := fun t => g (t.trans k'.symm)
          simp only [r,Pi.sub_apply,pr_out z,sub_zero]
        rw [f]; exact h _
    have p := add _ _ (ih r supp a) (h i)
    simpa [r] using p

theorem Z.of_proj (g : ∀ i, S.Z (S.pr i v)) : S.Z v :=
  S.split_all v (Z.zero S) (fun _ _ => Z.add) g

def H (S : System V F) : Square V F := Matrix.of fun i j =>
  if S.Hot i then (if S.Near i j then S.M i j else 0) else (1 : Square V F) i j

theorem H_cold (z : ¬S.Hot i) (v : V → F) : (S.H *ᵥ v) i = v i := by
  have r : S.H i = (1 : Square V F) i := by ext j; simp [H,z]
  change S.H i ⬝ᵥ v = v i
  rw [r]; exact congrFun (one_mulVec v) _

theorem H_hot (h : S.Hot i) (v : V → F) :
    (S.H *ᵥ v) i = (S.M *ᵥ S.pr i v) i := by
  apply sum_congr rfl
  intro j _
  simp only [H,Matrix.of_apply,if_pos h,pr]
  split <;> simp

theorem pr_H (d : Parameters S) (h : S.Hot i) (v : V → F) :
    S.pr i (S.H *ᵥ v) = S.pr i (S.M *ᵥ S.pr i v) := by
  refine pr_congr fun j e => ?_
  rw [H_hot ((e.hot d).mp h),← e.pr]

theorem H_pr (i : V) (v : V → F) :
    S.H *ᵥ S.pr i v = S.pr i (S.H *ᵥ v) := by
  ext j
  by_cases a : S.Hot j
  · rw [H_hot a]
    by_cases g : S.Near i j
    · rw [g.pr_eq,H_hot a,g.pr,pr_pr]
    have e : S.pr j (S.pr i v) = 0 := by
      ext k
      by_cases t : S.Near j k
      · rw [t.pr_eq,pr_out (fun h => g (h.trans t.symm))]
        rfl
      exact pr_out t _
    rw [pr_out g,e,mulVec_zero]
    rfl
  · rw [H_cold a]
    simp only [pr,H_cold a]

end
end FastLDMI.Star.System

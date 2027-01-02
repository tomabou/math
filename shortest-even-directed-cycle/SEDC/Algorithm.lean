import SEDC.Solver
import SEDC.ExactLift
import SEDC.InitialCostStart
import SEDC.Equations
import SEDC.GraphWeightCost
import SEDC.Valuation

/-!
# Assembly of the deterministic length algorithm

The graph supplies only its dimension and Boolean entries. All polynomial
coefficients, displacements, grids and probes are produced by the program
or occur solely in the correctness proof.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC

open WScaling hiding Row
open UCost WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial
open Cost.Integral UFast Fast Weighted.Capacity WSlope.Global
open scoped Classical

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ} {n : X → ℕ}

theorem cap_integer {v : X → ℤ} (hn : N E n) (hv : I E v) :
    N E (fun x => min (n x) (v x).toNat) := by
  have hc := I.branch (hv.lt (I.ofNat hn)) hv (I.ofNat hn)
  have h (x : X) :
      (if v x < (n x : ℤ) then v x else (n x : ℤ)).toNat = min (n x) (v x).toNat := by
    split <;> omega
  exact (hc.toNat (hn.small.mono (fun x => by rw [h]; exact min_le_left ..))).congr h

variable [Work S] [∀ i, CharP (S.k i) 2]
    {a ℓ : ℕ} {f : Cost.Integral.Family a 4 ℓ}

/-- The very first certified center is converted into a numerical
snapshot by the same charged routines as the subsequent centers. -/
theorem bootstrap (hn : N E n)
    (D : Solver.Data E f (fun x => F (n x) (S.k (χ x))))
    (hgrade : ∀ i, WSlope.Param.Graded (specialize (S.k i) f))
    (href : ∀ x, ∃ c : Labels (n x) → S.k (χ x),
      (Xmat (n x) c + Ymat (n x) c).det ≠ 0 ∧
        Certified (canonical 1 (specialize (S.k (χ x)) f)) (Frame.start c)) :
    Made E f (fun x => F (n x) (S.k (χ x))) (fun _ _ => 0)
      (fun x => initial (WScaling.budget (n x*n x+n x*n x) 4)
        (terms (F (n x) (S.k (χ x)))))
      (fun x => reserveSize a 4 ℓ (n x*n x+n x*n x)) := by
  obtain ⟨θ,hθ,hb⟩ := Initial.start (g := f) hn D.laws hgrade href
  have L := Compute.init_bundle 4 hn
  have hv : ListAccess E (fun x => solo (θ x)) := by
    refine ⟨.const 1,?_⟩
    intro Y σ D' e j hj Z τ U l
    exact hθ (e.trans l)
  apply L.made D.labels D.degree
  apply L.construct D.labels D.horizon D.degree D.laws hv
  intro x
  apply Fast.Reserve.cover
  · exact Fast.Reserve.start (hb x) rfl
  change 0 < (WScaling.budget _ _).toNat
  rw [← seed_eq, Int.toNat_natCast]
  exact Nat.succ_pos _

theorem wide_length (S : Spec) [Work S] [∀ i, CharP (S.k i) 2] :
    ∃ a, WideLengthCost S a := by
  obtain ⟨a,ℓ,f,ha,hℓ,hp,hf⟩ := Chart.universal
  have hL : Stable S f := fun i => Or.inr ((ringChar.eq (S.k i) 2).trans hp.symm)
  letI : ∀ i, Infinite (S.k i) :=
    fun i => Infinite.of_injective (grid (S.H i)) (grid_inj (S.H i) (S.k i))
  refine ⟨a,?_⟩
  intro X χ E n G hn hG hsize
  have hw (x : X) : a < n x*n x+n x*n x := by
    have h := hsize x
    have hm := Nat.le_mul_of_pos_right (n x) (show 0 < n x by omega)
    omega
  have hd (x : X) (j) : MvPolynomial.degreeOf j (F (n x) (S.k (χ x))) ≤ 4 :=
    (F_degree _ _ _).trans (by decide)
  have hne (x : X) : F (n x) (S.k (χ x)) ≠ 0 :=
    F_ne _ _ (by have := hsize x; omega)
  have D : Solver.Data E f (fun x => F (n x) (S.k (χ x))) := by
    refine ⟨ha, hw, by decide, Compute.labels hn, hd, fun x => Compute.binary_F _ _,
      fun x => Search.presents_F _ _,fun i => (hf (S.k i)).2.2.1,hL,?_⟩
    intro x p s hv P
    obtain ⟨z,hz⟩ := (Chart.open_centers hv (hd x) (hf (S.k (χ x))).2.1
      (hf (S.k (χ x))).1 hℓ P).exists_point
    exact ⟨z,hz (by simpa [Labels] using hw x)⟩
  have boot := bootstrap hn D (fun i => (hf (S.k i)).2.2.2)
    (fun x => Chart.reference (hne x) (hd x) (hf (S.k (χ x))).2.1
      (hf (S.k (χ x))).1 hℓ (hw x))
  have hs (x : X) : _root_.RCost.narrow (n x+1) (graphWeight (G x)) :=
    fun j => (graphWeight_natAbs_le _ j).trans_lt Nat.lt_two_pow_self
  obtain ⟨μ,hμ,hm⟩ := D.minimize hne boot (fun x => graphWeight (G x)) (hn.add (.const 1))
    hs (graphWeight_access hn hG)
  exact (cap_integer (hn.add (.const 1)) hμ).congr fun x => min_eq_length (hm x)

end SEDC

end

import Rank2.Normal.Cost
import Rank2.Forest.Verified

/-! # Deterministic commutative rank-two Edmonds, in elementary operations

One program per shape and requested output, valid for all fields.
See `Normal.Simple` for the restricted syntax. No computed addresses
or variable-length comparisons, and no table updates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Pencil Polynomial

/-- In both modes, accounting is on the very run returning the rank.
Recovery additionally returns an inclusion-minimal rank-preserving
support and this same support occurs in a maximum minor. The height
guarantee uses the very same program run on rational data. -/
theorem finite_program {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
      ∃ (q : Solver n p m) (w : ℕ),
        Normal.Simple (2+n+p+m) q ∧
        (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (h : K → ℕ),
          let R := q.run h a
          R.val.1 = rank a (Support.all m) ∧ R.work ≤ w ∧
            (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2)) ∧
        (∀ a : Data n p m ℚ, (q.run bits a).peak ≤ P.eval (inputLength a)) ∧
        (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) +
          (width m:ℝ)^((if full then 7/2 else 599/200)+ε)) := by
  obtain ⟨D,P,hD,H⟩ := algebraic_tree hε
  refine ⟨16*D+3,P,by positivity,fun n p m full => ?_⟩
  obtain ⟨t,w,ht,_,_,hw⟩ := H n p m full
  have hq := Normal.works ht
  refine ⟨Normal.restore t,Normal.budget w m,Normal.restore_simple t,?_,
    fun a => (hq.2 a).2.2.1,Normal.rate hε hw⟩
  intro K _ _ a h
  obtain ⟨hv,hc⟩ := Code.run_same (Normal.restore t) h (fun _ => 0) a
  dsimp only
  rw [hv,hc]
  exact hq.1 K a

end Rank2

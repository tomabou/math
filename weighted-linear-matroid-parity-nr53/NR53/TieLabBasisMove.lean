import NR53.TieLabRecovery
import NR53.PivotMeaning
import NR53.TieLabLiftRestore

/-! A principal nonsingularity test survives an invertible congruence preserving the selected and omitted axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Matrix Finset Skew Wedge Phys Front Classical Branched
open Wedge.Spin Phys.Reader Wedge.Spin.Crop
open scoped symmDiff
variable {F Y : Type} [Field F] [DecidableEq F] {n r p h : ℕ}
  {A : Mat F r p} {S T : Selection r} {L : Prices r h}
  {U V : Selection p} {w : Fin p → ℤ} {a : Layout p S n}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {K J C B D G H₀ : Matrix (Fin n) (Fin n) F}
  {π P Q σ : Fin n → ℤ} {g : Fin n → Y} {W : Set (Fin n)}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {r₀ : Bool} {κ : Replace.Packet F}
  {O R : Form F (Fin n → F)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

theorem push_test (t : Internal (fun i => i ∈ W) G)
    (u : Internal (fun i => i ∈ W) D)
    (s : D * G = 1) (h : G * D = 1) (v : NonsingularOn K W) :
    NonsingularOn (transport G K) W := by
  intro x d l
  have a (i) (w : i ∉ W) : (Gᵀ *ᵥ x) i = 0 := by
    by_contra z
    obtain ⟨j,q,f⟩ := vec_trace z
    exact f (d _ (fun m => w ((t j i q).mp m)))
  have b (i) (w : i ∈ W) : (K *ᵥ (Gᵀ *ᵥ x)) i = 0 := by
    have e : D *ᵥ (transport G K *ᵥ x) = K *ᵥ (Gᵀ *ᵥ x) := by
      rw [Matrix.mulVec_mulVec,transport,← Matrix.mul_assoc,← Matrix.mul_assoc,s,
        Matrix.one_mul,Matrix.mulVec_mulVec]
    rw [← e]
    by_contra z
    obtain ⟨j,q,f⟩ := vec_trace z
    exact f (l _ ((u i j q).mp w))
  have e := congrArg (fun y => Dᵀ *ᵥ y) (v _ a b)
  simpa only [Matrix.mulVec_mulVec,← Matrix.transpose_mul,h,Matrix.transpose_one,
    Matrix.one_mulVec,Matrix.mulVec_zero] using e

theorem test (t : Internal (fun i => i ∈ W) G) (h : IsUnit G) :
    NonsingularOn (transport G K) W ↔ NonsingularOn K W := by
  have u := (Matrix.isUnit_iff_isUnit_det _).mp h
  have a := Matrix.nonsing_inv_mul _ u
  have b := Matrix.mul_nonsing_inv _ u
  refine ⟨fun e => ?_,push_test t (internal_inverse t) a b⟩
  have z := push_test (internal_inverse t) t b a e
  rwa [transport_comp,a,transport_one] at z

/-! Whole pairs may change coordinates independently. Every singleton test includes the same old singleton axes. -/
structure BasisMove (a : Layout p S n) (G : Matrix (Fin n) (Fin n) F) : Prop where
  unit : IsUnit G
  group : ∀ i j, G i j ≠ 0 → i = j ∨
    ∃ k b c, i = a.leg (k,b) ∧ j = a.leg (k,c)

theorem on_pair (a : Layout p S n) (V : Selection p) (T : Selection r) (k : Fin p) (b : Bool) :
    a.leg (k,b) ∈ a.domain V T ↔ k ∈ V := by
  change _ ∈ a.order V ++ a.cuts T ↔ _
  rw [List.mem_append,a.real,a.single]
  constructor
  · rintro (⟨u,t,c,w⟩|⟨i,_,w⟩)
    · have v : k = u := congrArg Prod.fst (a.pair w)
      rwa [v]
    exact (a.apart _ _ w.symm).elim
  exact fun t => Or.inl ⟨_,t,b,rfl⟩

theorem BasisMove.base (v : BasisMove a G) (w : BaseForm A U S a J) :
    BaseForm A U S a (transport G J) := by
  refine ⟨w.basis,transport_alt _ w.alt,fun V T b => Iff.trans (test ?_ v.unit) (w.test V T b)⟩
  intro i j h
  rcases v.group i j h with rfl|⟨k,b,c,rfl,rfl⟩
  · rfl
  exact propext ((on_pair _ _ _ _ _).trans (on_pair _ _ _ _ _).symm)

end NR53.Repair.Actual.Forest

import NR15.Tier.TrialNames
import NR15.Tier.Core

/-!
O2 on the actual ordinary input. The unknown common set and the
deterministic scan need no rank or nondegeneracy hypotheses.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum Exterior
open scoped Classical
variable {F W : Type} [Field F] [Fintype W] [DecidableEq W] {x : Input F}
  (K : Matrix (B x) W F) (f : B x ⊕ W → F) (leg : Y x → B x ⊕ W)

def ordinaryPair : Option (P x) × Bool → Rows (B x) → F :=
  (data (table (white x) K f) (originalTag leg ∘ partAxis x)).col

omit [Fintype W] [DecidableEq W] in
theorem ordinary_data (T : Labels x) :
    bipartite (Matrix.of (fun r c => ordinaryPair K f leg (part T c) r)) = localForm K f leg T := by
  have e : originalTag leg ∘ partAxis x ∘ part T =
      tag (oldSet T) (white x = true) (leg ∘ indexLeg T) := by
    rw [part_copy,copies_origin]
  change bipartite (data (table (white x) K f) (originalTag leg ∘ partAxis x ∘ part T)) = _
  rw [e]
  rfl

def shared (F : Type) [Field F] (x : Input F) :
    Space F (Rows (B x)) (Option (P x)) →ₗ[F] (Ambient (B x) (Y x) → F) where
  toFun z := Sum.elim (Exterior.read z.1) (gather F (partAxis x) z.2)
  map_add' a b := by
    ext i
    cases i
    · rfl
    · simp
  map_smul' t a := by
    ext i
    cases i
    · rfl
    · simp

theorem shared_encode (T : Labels x) (v : Local T → F) :
    shared F x (Exterior.encode F (Rows (B x)) (part T) v) =
      diagram F (copies (oldSet T) (white x) (indexLeg T)) v := by
  change Sum.elim (Exterior.read (Exterior.write (v ∘ inl)))
    (gather F (partAxis x) (gather F (part T) (v ∘ inr))) = _
  rw [read_write,gather_comp,part_copy]
  rfl

theorem scalar (T : Labels x) :
    ∃ t : F, t ≠ 0 ∧ family K f leg T =
      t • shared F x (vector (ordinaryPair K f leg) ((trialPad x).lift T)) := by
  have k := (part_names T).kernel (ordinaryPair K f leg)
  rw [ordinary_data] at k
  obtain ⟨t,n,e⟩ := (k.transport (lineVec_response T)).ratio (vector_response _ _)
  exact ⟨t,n,by rw [family,← shared_encode,e,map_smul]⟩

theorem family_covered : Covered F (family K f leg) (3*(2*black x + 2)) := by
  have m : Fintype.card (Rows (B x)) = 2 * black x + 1 := by simp [B,two_mul]
  have h := Exterior.general (ordinaryPair K f leg) (by omega)
  rw [m] at h
  exact h.restrict (trialPad x) (shared F x) (scalar K f leg)

theorem family_bound {key : Labels x → ℤ} (h : Price key) :
    ∃ J : Labels x, J.card ≤ 3*(black x+1) ∧
      ∀ T ∈ greedy F (family K f leg) key, (T \ J).card ≤ 1 := by
  obtain ⟨J,n,c⟩ := family_covered K f leg key h
  exact ⟨J,by omega,c⟩

end NR15.Tier.Builder

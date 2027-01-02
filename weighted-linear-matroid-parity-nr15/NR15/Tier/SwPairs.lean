import NR15.Tier.SwDynamic
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {Z Z' : List (Fin n)} {init : Fin n → ℤ}

theorem pick_contains (h : Built r β π p σ T A₀) (t : respects root β)
    (b : Binary root) (u : Pick β Z) (m : i ∈ Z) (w : root i = root j) : j ∈ Z := by
  induction h generalizing Z with
  | void => cases u;contradiction
  | @pair a c _ _ _ e l o =>
    cases u with
    | empty => contradiction
    | full =>
      have z : root i = root c := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl
        · rfl
        exact Eq.symm t
      rcases eq_or_ne j c with h|h
      · simp [h]
      have k := b a c j (Eq.symm t) (w.symm.trans z) e h
      simp [k]
  | merge _ _ _ l r =>
    cases u
    rcases List.mem_append.mp m with m|m
    · exact List.mem_append.mpr (.inl (l t.1 ‹_› m))
    exact List.mem_append.mpr (.inr (r t.2 ‹_› m))
  | raise _ _ _ _ _ _ _ _ _ h =>
    cases u
    exact h t ‹_› m
  | adjust _ _ _ h => exact h t u m

theorem take_pairs (t : respects root β)
    (h : ∀ i j, root i = root j → (i ∈ Z ↔ j ∈ Z)) :
    ∃ Y, Pick β Y ∧ ∀ i, i ∈ Y ↔ i ∈ β.zone ∧ i ∈ Z := by
  induction β with
  | void => exact ⟨[],.void,by simp [Structure.zone]⟩
  | pair a b =>
    have y : a ∈ Z ↔ b ∈ Z := h a b t
    by_cases u : a ∈ Z
    · refine ⟨_,.full,?_⟩
      intro i
      simp [Structure.zone]
      grind
    refine ⟨_,.empty,?_⟩
    intro i
    simp [Structure.zone];grind
  | merge α β u w =>
    obtain ⟨Y,a,b⟩ := u t.1
    obtain ⟨W,c,d⟩ := w t.2
    refine ⟨_,.both a c,?_⟩
    intro i
    rw [List.mem_append,b i,d i,Structure.zone,Set.mem_union,or_and_right]
  | stretchBy _ _ u =>
    obtain ⟨Y,a,b⟩ := u t
    exact ⟨_,.high a,b⟩

theorem carry_pick (h : Built r α π p σ T A₀) (u : Pick α Z)
    (t : respects root α) (b : Binary root)
    (v : Built false β π' p' σ' T' B₀) (w : respects root β) (k : β.zone = Set.univ) :
    ∃ Y, Pick β Y ∧ Z.Perm Y := by
  obtain ⟨Y,a,j⟩ := take_pairs w (Z:=Z)
    (fun _ _ e => ⟨fun m => pick_contains h t b u m e,
      fun m => pick_contains h t b u m e.symm⟩)
  exact ⟨Y,a,(List.perm_ext_iff_of_nodup (h.distinct u) (v.distinct a)).mpr
    fun i => by rw [j,k];simp⟩

theorem equal_weight (t : Tolls τ init) (v : Tolls τ π') (u : Pick α Z)
    (x : α.Pairs (fun j i => PairId τ j i ∨ PairId τ i j)) :
    weight init Z = weight π' Z := by
  induction u with
  | void | empty => rfl
  | @full i j =>
    rcases (show PairId τ i j ∨ PairId τ j i from x) with ⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩
    · simp [weight]; have := t k;have := v k;omega
    simp [weight,t k,v k]
  | both _ _ a b => rw [BlockStep.append_cost,BlockStep.append_cost,a x.1,b x.2]
  | high _ a => exact a x

end NR15.Radius

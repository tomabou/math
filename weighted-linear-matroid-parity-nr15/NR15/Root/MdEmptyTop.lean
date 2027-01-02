import NR15.Root.MdEmptyAscend
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Migrate
open NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

open NR53.Replace.Adaptive
local notation "same" => Function.Embedding.refl (Fin n)


open Matrix Module NR53.Skew NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
variable {m : ℕ} {ε : Fin n ↪ Fin m} {q : ℕ → ℤ}
  {V : Type} [Fintype V] [DecidableEq V] {B : Base V n} {D : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {l₁ : List V} {w d τ : ℤ} {f₀ : Dual F (Fin n → F)}
  {sl : Circuit.Slots V ε}

theorem top_return
    (h : Question (same) sl B U D l₁ H σ q Δ t (arm n x k) w d τ f₀)
    (r : ∀ i, (Refill.tag x n).past k i = f₀ (axis F i))
    (a : Disjoint (arm n x k) Δ)
    (b : ∀ g, Disjoint (arm n x k) (B.area g))
    (iso : Isolated sl B U D) (c₀ : CutList l₁) : Returns x σ k t := by
  have c : ClosedCuts (same) B (arm n x k) ([] : List V).toFinset :=
    ⟨by simp,fun i y g z => (Set.disjoint_left.mp (b g) y z).elim⟩
  have q' : Exactly Δ (arm n x k) [] :=
    fun i => iff_of_false List.not_mem_nil (fun z => Set.disjoint_left.mp a z.1 z.2)
  have ans := h.request [] [] List.nodup_nil c List.nodup_nil q'
  refine blank_return (K:=contactForm sl B U D l₁ (Circuit.Pad (same) H)) (ε:=ε)
    (f₀:=f₀.comp (rollBack (same) sl B U D l₁)) ?_ ans
  intro i l
  have z := (c.read iso List.nodup_nil rfl c₀
    (j₃:=ε i) (Or.inl ⟨i,l,rfl⟩)).1
  rw [r,LinearMap.comp_apply,rollBack,LinearMap.comp_apply,LinearMap.comp_apply,← z]
  congr 1
  ext j
  change (axis F i) j = axis F (ε i) (ε j)
  simp [axis, Pi.single_apply]

end NR15.Root.Migrate

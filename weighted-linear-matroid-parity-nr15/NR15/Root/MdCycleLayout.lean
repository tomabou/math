import NR15.Root.MdCycleContext
import NR15.Flag.MZAccess
import NR53.DunlinBasisRename
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cycle
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Crop
open scoped symmDiff Classical
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B B' : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {i j a₀ b₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ Γ' : V → Upper (Fin n)} {U U' : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β β' : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F
local notation "Iso" => (Fin n → F) ≃ₗ[F] (Fin n → F)

variable {O O' : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E E' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}
  {e e' : Fin n ≃ Fin n} {v w : Act F n} {X₀ : Set (Fin n)}
local notation "emb" => (Function.Embedding.refl (Fin n))
local notation "incl₀" => (incl F e.toEmbedding)

open NR15.Flag.Macro.Migrate (shift)
variable {S₃ : Selection r} {sub : S ⊆ S₃} {q₀ : Reprice.Task (Ordinary.Name p S₃) n}
  {p₃ : Parent F V n k (mates (Branched.layout q₀))}
  {p₄ : Parent F V n k (mates (Branched.layout (shift e q₀)))}
  {s : Fin n → Bool}
local notation "unit₀" => Branched.Layout.restrict (Branched.layout q₀) sub
local notation "unit₁" => Branched.Layout.restrict (Branched.layout (shift e q₀)) sub

theorem extension (e : Fin n ≃ Fin n) (q₀ : Reprice.Task (Ordinary.Name p S₃) n) :
    mates (Branched.layout (shift e q₀)) = pairs e (mates (Branched.layout q₀)) := by
  funext i j
  apply propext
  exact exists_congr fun x => exists_congr fun y =>
    and_congr e.eq_symm_apply e.eq_symm_apply

theorem manager (p₃ : Parent F V n k (mates (Branched.layout q₀))) (e : Fin n ≃ Fin n) :
    ∃ p₄ : Parent F V n k (mates (Branched.layout (shift e q₀))), Bound e p₃ p₄ := by
  rw [extension]
  exact parent _ _

theorem shift_pair (i : Fin p × Bool) :
    e ((unit₁).leg i) = (unit₀).leg i := e.apply_symm_apply _

theorem shift_unit (i : ↥S) :
    e ((unit₁).unit i) = (unit₀).unit i := e.apply_symm_apply _

theorem domains (A : Selection p) (B : Selection r) :
    Set.range (fun i : ↥((unit₁).domain A B) => e.toEmbedding i.val) = (unit₀).domain A B := by
  ext i
  constructor
  · rintro ⟨⟨j,y⟩,rfl⟩
    change j ∈ (unit₁).order A ++ (unit₁).cuts B at y
    change e j ∈ (unit₀).order A ++ (unit₀).cuts B
    rw [List.mem_append,(unit₁).real,(unit₁).single] at y
    rw [List.mem_append,(unit₀).real,(unit₀).single]
    rcases y with ⟨k,h,d,rfl⟩|⟨k,h,rfl⟩
    · exact .inl ⟨_,h,d,shift_pair (sub:=sub) _⟩
    · exact .inr ⟨_,h,(shift_unit _).symm⟩
  · intro y
    change i ∈ (unit₀).order A ++ (unit₀).cuts B at y
    rw [List.mem_append,(unit₀).real,(unit₀).single] at y
    rcases y with ⟨k,h,d,rfl⟩|⟨k,h,rfl⟩
    · exact ⟨⟨_,List.mem_append_left _ ((unit₁).real.mpr ⟨k,h,d,rfl⟩)⟩,shift_pair (sub:=sub) _⟩
    · exact ⟨⟨_,List.mem_append_right _ ((unit₁).single.mpr ⟨k,h,rfl⟩)⟩,shift_unit _⟩

theorem represents (v : Branched.Represents A J S (unit₀) (reads (forestForm M A₀) E))
    (g : Tracks e.toEmbedding A₀ A₁) (z : Tracks e.toEmbedding E E') :
    Branched.Represents A J S (unit₁)
      (reads (forestForm (M.pull (incl₀)) A₁) E') := by
  have eq (x : Ext F (Fin n → F)) : reads (forestForm M A₀) E (push (incl₀) x) =
      reads (forestForm (M.pull (incl₀)) A₁) E' x := by
    rw [g.forest]
    change vac ((forestForm M A₀).C (E (push (incl₀) x))) =
      vac (((forestForm M A₀).pull (incl₀)).C (E' x))
    rw [z,Form.natural,vac_push]
  intro V T u X h m
  rw [← eq,Branched.term_mapped]
  apply v V T u _ (h.map e.toEmbedding.injective)
  rw [← domains (e:=e) (sub:=sub),← m]
  ext i
  simp only [Set.mem_ofPred_eq,List.mem_map,Set.mem_range,Subtype.exists,exists_prop]

theorem rates (v : Rates (unit₀) J w₀ L η) :
    Rates (unit₁) J w₀ L (η ∘ e) := by
  refine ⟨fun i => ?_,fun j => ?_⟩
  · rw [Function.comp_apply,Function.comp_apply,shift_pair,shift_pair,v.pair]
  rw [Function.comp_apply,shift_unit,v.solo]

end NR53.Wedge.Spin.Deferred.Nested.Cycle

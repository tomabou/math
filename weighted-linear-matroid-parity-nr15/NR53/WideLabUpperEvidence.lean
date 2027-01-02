import NR53.CableJob

/-! The local hypotheses needed by run compression, independent of the forest below each stop. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder
open Finset Matrix Module Skew Wedge Wedge.Spin Nested
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {o j t : ℕ}

variable {x : Job F} {e : I ≃ Fin x.width}
  {Δ : Set I} {Z W : List I} {K A : Form F (I → F)} {π p s : I → ℤ}
  {α : Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
open Replace
variable {y : Job F} {g : I ≃ Fin y.width} {cut len : ℕ → ℕ} {lag : Grid ℤ}
  {k b : ℕ} {i : I}

structure Survey (x : Job F) (e : I ≃ Fin x.width) (s π : I → ℤ)
    (K : Form F (I → F)) (Z : List I) : Prop where
  span : ∃ L, (x.archive e).Span 0 x.count L
  readable : Readable x e π {i | i ∈ Z} K
  unique : Z.Nodup
  line : ∀ {o}, o < x.count → (x.archive e).LineAt {i | i ∈ Z} K o
  point : ∀ {o}, o < x.count → ∃ j a, Point (x.archive e) (x.session e) {i | i ∈ Z} s o j a

variable (a : Survey x e s π K Z)
include a

theorem Survey.masks : x.shape.Sound := sound a.span.choose_spec

theorem Survey.live : x.shape.live.card = Z.length := by
  let f := fun i => (e i).val
  have g : x.shape.live = Z.toFinset.image f := by
    ext i
    rw [Grove.live,mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨b,c⟩
      obtain ⟨j,y⟩ := e.surjective ⟨i,b⟩
      have w : (e j).val = i := congrArg Fin.val y
      exact ⟨j,List.mem_toFinset.mpr ((a.readable.flip j).mp (by rw [w];exact c)),w⟩
    · rintro ⟨j,v,rfl⟩
      exact ⟨(e j).isLt,(a.readable.flip j).mpr (List.mem_toFinset.mp v)⟩
  rw [g,card_image_of_injective _ (fun _ _ d => e.injective (Fin.ext d)),
    List.toFinset_card_of_nodup a.unique]

end NR53.Postorder

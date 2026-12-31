import NR53.WideLabUpperWaveMove

/-! The mask and row enumeration bound both exposed widths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

open Nested

theorem enumerated {k : ℕ} {f : Mem Bool} {a : Ids} (g : Lists f k a) :
    ((range k).filter (fun i => f i = true)).card = a.1 := by
  have e : (range k).filter (fun i => f i = true) = (range a.1).image a.2 := by
    ext i
    rw [mem_filter,mem_range,mem_image]
    constructor
    · intro h
      obtain ⟨j,d,u⟩ := g.all _ h.1 h.2
      exact ⟨j,mem_range.mpr d,u⟩
    rintro ⟨j,d,rfl⟩
    exact g.valid _ (mem_range.mp d)
  rw [e,card_image_of_injOn,card_range]
  exact fun _ u _ v w => g.inject _ (mem_range.mp u) _ (mem_range.mp v) w

theorem active_le (x : Wave F) : x.job.shape.live.card ≤ x.height := by
  have h : Lists x.flips x.width (Flip.build x.flipArg).2.1 := enumerate_spec _ _
  refine le_trans ?_ (le_max_left (Flip.build x.flipArg).2.1.1 _)
  rw [← enumerated h]
  refine card_le_card ?_
  intro i u
  obtain ⟨d,z⟩ := mem_filter.mp u
  refine mem_filter.mpr ⟨d,?_⟩
  have e : i < x.width := mem_range.mp d
  rw [flips,tab_in _ _ e,ite_eq_left (show x.live i = true from z)]

end Wave
end NR53.Branched.UpperFile

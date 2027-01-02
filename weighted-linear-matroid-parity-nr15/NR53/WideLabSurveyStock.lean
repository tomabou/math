import NR53.WideLabSurveyAllowed

/-! Actual launch conditions for compact physical postorder. -/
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

open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Rounds Contacts.Remap
variable {m U : ℕ} {δ : ℝ}

theorem Ready.partners (d : Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (two : 2 ≤ W.length) : Partners c.zone := by
  have o := d.outside
  have u := d.unique
  intro i _
  rcases W with _|⟨j,_|⟨k,L⟩⟩
  · simp at two
  · simp at two
  have v : j ≠ k := fun e => (List.nodup_cons.mp u).1 (by simp [e])
  by_cases h : j = i
  · exact ⟨k,o _ (by simp),fun f => v (h.trans f.symm)⟩
  exact ⟨j,o _ (by simp),h⟩

structure Stock (x : Wave F) (s : Fin x.width → Bool) (M : Mem (Pile F)) (D m U : ℕ) : Prop where
  dimension : 0 < m
  maximum : m ≤ U
  width : x.width ≤ U
  rank : Fintype.card {i // s i = true} ≤ m
  linear : x.old.1 ≤ 100*U
  depth : logFactor D ≤ 8*logFactor (200*U)
  compact : Bands.Compact x.width x.board.2.1 x.job.1
  padded : Reduce.Peel.Padded x.width x.job.1
  uses : Uses x.width x.job.1 M
  bounded : Pages.Compressed.Bounded M x.width D

end Wave
end NR53.Branched.UpperFile

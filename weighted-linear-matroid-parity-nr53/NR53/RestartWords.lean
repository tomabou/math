import NR53.RestartPlan

/-! The scalar contraction against a specified set of missing units tests exactly the corresponding principal submatrix of the initial form. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {a : ↥S} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

variable {X Y : List (Fin n)} {V : Selection p}

open Spin

theorem Design.test (z : Design τ x α q P₀ A₀ H) (a : Spin.Pick α X)
    (e : X.Perm ((layout τ).order V)) (T : Selection r) :
    vac (H.C (fixedAxes F (axes (mate τ) (gate τ) T) * A₀ (term F X.reverse))) ≠ 0 ↔
      NonsingularOn (topForm H A₀) ((layout τ).domain V T) := by
  let Y := (layout τ).cuts T
  have out : ∀ i ∈ Y, i ∉ α.zone := Aligned.separate ⟨z.area,cycles z.pairs⟩ T
  have y : OnAxes α.zoneᶜ (term F Y) := term_in out
  have d : (Y ++ X.reverse).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨(layout τ).singles T |>.1,List.nodup_reverse.mpr (z.built.distinct a),
      fun i h j t r => out i h (r.symm ▸ a.belongs j (List.mem_reverse.mp t))⟩
  have h : {i | i ∈ Y ++ X.reverse} = (layout τ).domain V T := by
    ext i
    simp only [Layout.domain,Layout.used,Set.mem_ofPred_eq,List.mem_append,List.mem_reverse,e.mem_iff,Y]
    exact or_comm
  rw [cuts]
  change vac (H.C (term F Y * A₀ (term F X.reverse))) ≠ 0 ↔ _
  rw [← z.built.confined.remote.product y,← show term F (Y++X.reverse) = _ from word_append _ _ _,
    forestForm_vac H z.built.operator z.built.confined.one]
  rw [← h,← Layout.corners]
  exact pf_test d

end NR53.Branched.Restart

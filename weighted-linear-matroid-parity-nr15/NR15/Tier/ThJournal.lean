import NR15.Tier.TgJournal
import NR53.TieLabMidPrinted

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
namespace Release

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {p s π : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u v : Fin n → Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)} {z : Roll.Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
  {X : Set (Fin n)} {γ : Upper (Fin n)}

variable {m : Menu n}

open Branched.Rescan.Period

variable [NeZero n] {x : Cabinet F} {V : Grid F} {τ : Account n}
  {J : Matrix (Fin n) (Fin n) F}
  {H U : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {Y : H → FamilyOut F (Fin n)} {W : Set H}


structure Present (X : Set (Fin n)) (x : Cabinet F) (J : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) (γ : Upper (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (K : Form F (Fin n → F)) : Prop where
  basis : mat A₀ = M
  full : physical (forestForm K A₀) = Uncut.change J M
  top : physical K = outside (currentPin n x) J
  legal : Legal (evalAt n x.1.1.1.2) (Front.paint n x.1.1) K
  blank : Blank γ.full K
  off : ∀ i ∉ γ.zone, evalAt n x.1.1.1.2 i = leafPrice n x i

theorem Printed.present (a : Printed m τ.root X x (Uncut.change J M) M γ P A₀)
    (r : Permit m τ.root X x) (w : StageAt τ (fun _ => (0:Fin n)) x V J M) :
    Present X x J M γ A₀ (matrixForm (outside_alt (currentPin n x) w.matrix.1)) := by
  let g := currentPin n x
  have t := rootbook w
  have y := t.view
  have c := a.kept.taped.built.confined
  rw [a.zone] at c
  have g₀ := whole y (fun i => (r.closed i).symm) r.flat c a.samples
  have f := outside_alt g w.matrix.1
  have intra (i j) (h : g i = g j) : outside g J i j = 0 := ite_eq_left h
  refine ⟨ByOwner.sampled_map g₀ c.one,?_,?_,?_,?_,?_⟩
  · ext i j
    exact (g₀.project c.one _ (Set.mem_univ i) (Set.mem_univ j)).trans
      (restore_entry y intra f _ _)
  · ext i j
    exact matrix_at f i j
  · intro i j h
    rw [matrix_at] at h
    have p : g i ≠ g j := fun e => h (intra i j e)
    rw [outside,Matrix.of_apply,ite_eq_right p] at h
    have d := t.graded i j h
    refine ⟨w.safe _ _ rfl p h,?_⟩
    change Branched.signs (shade n x) i + Branched.signs (shade n x) j = 0
    unfold Branched.signs
    rw [d]
    cases shade n x i <;> simp
  · intro i j h
    rw [matrix_at]
    exact intra _ _ (a.together i j h)
  intro i h
  rw [a.zone] at h
  have l := r.flat i h
  have f₀ := (t.valid i).head.mpr l
  simp [leafPrice,startPrices,originalPrice,adjust,buried,l,f₀]

theorem Printed.form_of (a : Printed m τ.root X x (Uncut.change J M) M γ P A₀)
    (r : Permit m τ.root X x) (w : StageAt τ (fun _ => (0:Fin n)) x V J M)
    (h : currentPin n x = Wedge.home R) (e : D.B = Repair.mask R J) :
    Present X x J M γ A₀ (matrixForm D.form) := by
  have k : D.B = outside (currentPin n x) J := by
    rw [e,h]
    ext i j
    simp only [Repair.mask,outside,Matrix.of_apply,home_iff]
  have q : matrixForm D.form = matrixForm (outside_alt (currentPin n x) w.matrix.1) :=
    by congr
  rw [q]
  exact a.present r w

end Release
end NR53.Repair.Actual.Middle.Veil

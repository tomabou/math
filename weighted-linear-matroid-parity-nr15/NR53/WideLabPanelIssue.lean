import NR53.WideLabPanelCut

/-! D.3. Convert a registered tagged reply to the reprinted branch with the same price, grade and actual endpoints. -/
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace NR53.Phys.Reader.Credentials
open Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

open Wedge.Recover
variable {D : Type} [DecidableEq D]
  {τ : Fin n → D → Prop} {q q' : Tagged F (Fin n) D}
  {J J' : Finset D} {v₀ : Inventory F D n} {e : D} {w z w' z' : ℤ}
  {S : Set (Fin n)} {T : Fin n → Tagged F (Fin n) D}
  {X Y Z : List (Fin n)} {B₀ B₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {g g' h₀ h₁ : Ext F (Fin n → F)}
open Wedge.Spin.Deferred
variable {a₀ b₀ : Fin n} {s₀ : Fin n → ℤ} {G₀ : Set (Fin n)} {l : ℤ}
  {M₀ : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A₃ : Form F (Fin n → F)} {v₁ : Fin n → F} {h₁' : v₁ a₀ = 1}
  {R₀ : Type} [Fintype R₀] [DecidableEq R₀] {j₀ : R₀}
  {Θ : R₀ → Tagged F (Fin n) D}

set_option maxHeartbeats 1250000 in
theorem issued (z : Certified τ L A u q)
    (child : Built false α π p s P A₀) (area : α.zone = L)
    (f : Realizes (stretch p a₀ 1) s (installed P p A₃ a₀ v₁) (stars F a₀ L))
    (r : Realizes (stretch p a₀ 1) s (forget q) (stars F a₀ L))
    (d : Parallel (installed P p A₃ a₀ v₁) (forget q))
    (off : Confined (liftAt A₃ a₀ v₁ h₁') L)
    (sample : Samples L (A₀.trans (liftAt A₃ a₀ v₁ h₁')) u A)
    (event : send (q J) p s a₀ b₀ B₀ B₁ 0 0 g g') (nz : g' ≠ 0) :
    send (installed P p A₃ a₀ v₁) p s a₀ b₀ B₀ B₁ 0 0 g g' ∧
      ∃ X, Origin L (footprint τ J) ((A₀.trans (liftAt A₃ a₀ v₁ h₁')).trans B₀) g X := by
  subst L
  obtain ⟨x,y,v,rfl,rfl⟩ := event
  have h := parallel_tight d r f ⟨J,v⟩ (fun e => nz (by rw [e,map_zero]))
  obtain ⟨X,m⟩ := (z v).apply (child.operator.chain (lift_spin _ _ _ _))
    (child.confined.thenOp off) sample
  exact ⟨⟨x,y,h,rfl,rfl⟩,X,m.nodup,m.inside,m.labels,m.central,
    congrArg B₀ m.equation⟩

end NR53.Phys.Reader.Credentials

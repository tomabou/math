import NR15.Root.LexCast
import NR15.Root.WireCount

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol.Sheet
open DNS.Spine
variable {x y : Sheet F} {Z : Stages I F} {f : I → F} {ρ : I → ℕ}
    {A : Sequence I F} {J : Net.Plan} {v : ℕ → I → F} {η : ℕ → Finset I}
    {R V X D : Finset ℕ} {L : Log F}

theorem Reports.highest (a : Reports f (tables K Z) A)
    (s : Stars K h) (e : Suite K h ρ univ Z) (m : Saturated K h f) :
    LexNormal K h univ f ρ A := by
  obtain ⟨ι,o,u⟩ := e
  have d := u.prevails s (Front.initial K h ρ) (empty_union _) m o
    (by simp [Before]) (Endure.single h ρ ι TestPath (skip I F)).strong
  refine ⟨ι,o,a.normal s (u.placement.readout s (Front.initial ..) (empty_union _) m),?_⟩
  intro P v B e g l n T t w
  obtain ⟨H,u',p,q⟩ := a.found e l n
  rw [← q] at t ⊢
  exact d _ _ _ p _ w.hit.1.2.1 t w.hit.2

theorem Prepared.highest (p : Prepared K f Z x R V X D v η J)
    (s : Script X D x J y L) (w : Stars K h)
    (e : Suite K h ρ univ Z) (m : Saturated K h f) :
    LexNormal K h univ f ρ (sequence x y v η L) :=
  (p.reports s).highest w e m

end Symbol.Sheet

end NR15.Root.Flag

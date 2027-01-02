import NR15.Root.MdAssemble
import NR15.Tier.BmPhysical
import NR15.Root.MdExact
import NR15.Root.MdSignal
import NR53.WideLabCompleted

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}
variable {ρ ρ' φ : I → I} {α β : Upper I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}
variable {Δ Δ' : Set I} {z z' : Ext F (I → F)} {K : Form F (I → F)}
open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {τ : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}

theorem Ready.vacuum (r : Ready α ρ Ω π σ p s γ ξ Q A₀) (leg : Legal p s A) :
    ∃ x, Recover α ρ Ω π σ p s γ ξ Q A₀ x ∧ vac (A.C x) ≠ 0 := by
  obtain ⟨x,y,⟨_,_,e,_,_,a⟩,v⟩ := witness (vac.toLinearMap.comp (exactForm p A).C) r.rich
    (show vac ((exactForm p A).C 1) ≠ 0 by rw [Form.one,map_one];exact one_ne_zero)
  have nz : y ≠ 0 := by intro t;rw [t,map_zero] at v;exact v rfl
  change vac ((exactForm p A).C y) ≠ 0 at v
  unfold exactForm at v
  rw [(e.contract leg.zero_slack).scalar.2,ite_eq_left rfl] at v
  exact ⟨x,a nz,v⟩
theorem Ready.complete (r : Ready α ρ Ω π σ p s γ ξ Q A₀)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i) (a : α.uniform σ)
    (leg : Legal p s A) :
    ∃ x ρ' Z₀ q t P A₁ B E X K, Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X ∧
      Restored α ρ ρ' Ω π σ p γ ξ A A₀ Z₀ q K := by
  obtain ⟨x,⟨ρ',Z₀,q,t,P,A₁,B,E,X,c⟩,u⟩ := r.vacuum leg
  obtain ⟨K,g⟩ := c.completed o base a leg u
  exact ⟨x,ρ',Z₀,q,t,P,A₁,B,E,X,K,c,g⟩

end NR53.Wedge.Spin.Deferred.Nested

namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

theorem signal_of_test {w b : ℤ} {L : Set (Fin n)}
    (g : Spin A₀) (one : A₀ 1 = 1)
    (r : Restored c ρ φ L π χ τ w b M (G₀.trans A₀) Y p₂ K)
    (u : Upper.Display true c φ (twist Y π) p₂ (twist Y χ) Q A₁ N)
    (h : Upper.Residue c (twist Y π) (twist Y χ) H) (eq : K = H.plus (forestForm N A₁)) :
      Signal c ρ φ π χ (reads (forestForm M A₀) G₀)
        (scalarRow (forestForm N A₁)) Y [] H := by
  subst K
  refine ⟨u.clean.build.separate,fun _ _ v => v.positive u.clean.build,
    by simpa using r.nodup,by simp,r.pairs,by simpa using h,?_⟩
  intro z
  rw [List.append_nil,reads,LinearMap.comp_apply,reads_eq g one]
  have e := r.equation z
  rw [Form.combine] at e
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply] at e
  rw [LinearEquiv.coe_coe,e]
  have a := r.nonzero
  rw [LinearEquiv.trans_apply] at a
  change _ ↔ vac ((forestForm N A₁).C (H.C z)) ≠ 0
  simp [a]


variable {O : V → FamilyOut F (Fin n)}

def offers (B : Base V n) (D : V → Act F n) (Γ : V → Upper (Fin n)) (U : V → Op)
    (O : V → FamilyOut F (Fin n)) (g : V) : Tagged F (Fin n) (Fin n) :=
  physical (Γ g).zone ((U g).trans ((D g).op (B.axis g)))
    (send (O g) (B.price g) B.side (B.axis g) (D g).pin ((D g).op (B.axis g)) (D g).tight)

/-- Data fixed while descendants run. The action D is the only part changed at a turn. -/
structure Saved (B : Base V n) (θ : Fin n → Fin n) (π₀ : Fin n → ℤ)
    (Γ : V → Upper (Fin n)) (U : V → Op) (O : V → FamilyOut F (Fin n)) : Prop where
  odd : ∀ i, B.side i % 2 = 1
  zone : ∀ g, (Γ g).zone = B.area g
  hue : ∀ g, (Γ g).uniform B.side
  child : ∀ g, ∃ (r : Bool) (Q : FamilyOut F (Fin n)) (A₀ : Op) (Z : Form F (Fin n → F)) (v : Fin n → F)
      (h : v (B.axis g) = 1),
    Upper.Build r (Γ g) θ π₀ (B.price g) B.side Q A₀ ∧ Legal (B.price g) B.side Z ∧
    Allowed (B.price g) B.side (B.axis g) v ∧
    Confined (liftAt Z (B.axis g) v h) (Γ g).zone ∧
    U g = A₀.trans (liftAt Z (B.axis g) v h) ∧ O g = installed Q (B.price g) Z (B.axis g) v ∧
    Realizes (stretch (B.price g) (B.axis g) 1) B.side (O g) (stars F (B.axis g) (Γ g).zone)

theorem Saved.off (z : Saved B θ π₀ Γ U O) (g : V) : Confined (U g) (B.area g) := by
  obtain ⟨_,_,_,_,_,_,b,_,_,u,q,_⟩ := z.child g
  rw [q,← z.zone]
  exact b.confined.thenOp u

theorem Saved.storage (z : Saved B θ π₀ Γ U O) (h : Lineage B D) :
    Storage B D θ π₀ Γ U (offers B D Γ U O) := by
  refine ⟨z.odd,h,z.zone,z.hue,z.off,?_⟩
  intro g l pos
  obtain ⟨r,Q,A₀,Z,v,w,b,leg,a,off,u,y,f⟩ := z.child g
  have held := (h g).proper.held
  rw [← z.zone] at held
  rw [y] at f
  rw [u]
  refine ⟨unfold_branch held z.odd pos b leg a off f,Panel.cut held z.odd pos b leg a off f ?_⟩
  intro J x y' m _
  unfold offers at m
  rw [y,u] at m
  exact m

theorem Saved.fresh (z : Saved B θ π₀ Γ U O) :
    Storage B (starter F B) θ π₀ Γ U (offers B (starter F B) Γ U O) :=
  z.storage (traced F B)

end NR53.Wedge.Spin.Deferred.Nested

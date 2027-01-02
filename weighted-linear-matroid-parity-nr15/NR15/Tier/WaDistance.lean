import NR15.Tier.SvDistance
/-! Quantitative comparison at a cut which may split both forests. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}

variable {P₀ P₁ : FamilyOut F I} {α β : Spin.Structure I} {π : I → ℤ} {r₀ : Bool}

variable {Y : Set I} {g : Spin B} {g' : Spin E}

variable {W G : Matrix I I F} {C : Form F (I → F)} {R : (I → F) ≃ₗ[F] (I → F)}


theorem Window.measure (h : Window s t W d) (b : B 1 = 1) (v : E 1 = 1)
    (q : forestForm A B = forestForm C E) (r : ∀ x, Wᵀ *ᵥ mat E x = mat B x)
    (m : Bound t t (shift (g'.chain (paired C)) N) e) :
    Bound s s (shift (g.chain (paired A)) N) (e + 2*d) := by
  let p := g.chain (paired A)
  let p' := g'.chain (paired C)
  have o := h.relative (g:=p) (g':=p') (root_one b A) (root_one v C) q
    (fun x => by rw [root_mat g' v,root_mat g b];exact r x)
  have e : shift (p.reverse.chain p') (shift p N) = shift p' N := by
    rw [shift_chain p.reverse p',unshift]
  rw [← e] at m
  exact m.unconj o


theorem radius_bound (h : Built r₀ α π s t P₀ B) (p : Paired Y α)
    (old : α.zone = Set.univ) (q : Legal s t A)
    {s' t' π' : I → ℤ} {r' : Bool}
    (u : Built r' β π' s' t' P₁ E) (m : Paired Y β)
    (fresh : β.zone = Set.univ) (w : Legal s' t' C)
    (z : forestForm A B = forestForm C E)
    (k : Window s s' W d) (v : ∀ x, Wᵀ *ᵥ mat E x = mat B x) (b : 0 ≤ radius Y β + 2*d) :
    radius Y α ≤ radius Y β + 2*d := by
  obtain ⟨g,_,_,_,h₀⟩ := build h p
  obtain ⟨f,_,_,_,u₀⟩ := build u m
  have r := u₀.complete fresh w
  exact h₀.limit old q b
    (k.measure (g:=g) (g':=f) h.confined.one u.confined.one z v r)


end NR15.Radius

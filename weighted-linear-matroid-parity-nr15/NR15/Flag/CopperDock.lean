import NR15.Flag.CopperShape
/-! Only the mixed contacts of the light children and the
current trial are needed, even for clipped representatives. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Copper
open NR15.Flag.Ordered NR15.Run NR15.Flag.Numerical
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open Pf.Tag.Setting
open Ordered.TF
variable [Fintype L] [DecidableEq F]
    {d : ↥(TF.Children z k) → Ledger F N L} {b : ↥(TF.Children z k)}

open Bundle NR15.Root.Flag



variable {w : Cells d → Fin N → F} {Z : Fin N → F} {u : Bench F}
    {v : ChildrenAt z k → ℕ} {j : Cells d → ℕ}
    {B : Wedge.Form F (Fin N → F)}
    {E : (Fin N → F) →ₗ[F] (Fin N → F)}
    {α : ChildrenAt z k → ℕ} {tag : L → ℕ}
    {P₀ Q₀ : Mix.Reg F N} {loc : Cells d → ℕ}


local notation "threshold₀" => (Drain.before R p h (R.hub k))
local notation "height₀" => (Prod.fst (h (R.hub k)))
local notation "source₀" => (source u)
local notation "job₀" => (request u)
local notation "desk₀" => (desk (bar u))
local notation "heavy₀" => (heavyArms d b)
local notation "mass₀" => (NR15.Root.TF.mass heavy₀ (charcoal d))

variable (r : Shadow.Screen.Ready d w)
    (clean : NoInside R D.B) (h₁ : Shadow.Remote B E z.hubs)
    (a₀ : Setup d b v j loc α tag u)
    (sheet : Mix.Covers B.val P₀ Q₀ u.2.1.2.1)
    (outer : ∀ i : Cells d, i.1 ≠ b → ∀ c : Bool, (c = false ∨ charcoal d i = true) →
      P₀ c (loc i) (E (w i)))
    (inner : ∀ i : Cells d, ∀ c : Bool, (c = false ∨ charcoal d i = true) →
      Q₀ c (loc i) (E (w i)))
    (trial₀ : ∀ i, u.2.1.2.2.1 (loc i) = Shadow.Screen.read d w i)


include sheet outer inner
theorem read_pair (i l : Cells d) (m : i.1 ≠ b)
    (g : charcoal d i = true ∨ charcoal d l = true) :
    -u.2.1.2.1 (loc i) (loc l) = B.val (E (w l)) (E (w i)) := by
  rw [B.skew (E (w l)) (E (w i))]
  rcases g with g|g
  · rw [sheet false _ _ (outer _ m _ (.inr g)) _ _ (inner _ _ (.inl rfl))]
  rw [sheet true _ _ (outer _ m _ (.inl rfl)) _ _ (inner _ _ (.inr g))]

include a₀ clean h₁ r
theorem figure (i l : Cells d) (m : i.1 ≠ b)
    (g : charcoal d i = true ∨ charcoal d l = true) :
    value (bar u) (j i) (j l) = TF.input d l i := by
  rw [value,a₀.parent,a₀.parent,a₀.wages_at,a₀.wages_at,Shadow.Screen.read_live r clean h₁]
  simp only [a₀.root.unique.eq_iff]
  have v (i : Cells d) : slot (bar u) (j i) = loc i := a₀.route i
  rw [v,v]
  have p : -(bar u).2.1 (loc i) (loc l) = B.val (E (w l)) (E (w i)) :=
    read_pair sheet outer inner i l m g
  rw [p] <;> congr 2

include trial₀
theorem docked : TF.Docked d b v j α tag job₀ := by
  refine ⟨a₀.root,a₀.chosen,?_,?_,a₀.limits,a₀.duration,a₀.tickets⟩
  · intro i
    rw [a₀.trial_eq,trial₀,Shadow.Screen.starts r]
  intro i l m h
  have e := a₀.side i m
  have y := (get (a₀.named i) (a₀.named l) e (by rw [a₀.keys.color,a₀.keys.color];exact h))
  rw [a₀.keys.color] at y
  exact y.trans (figure r clean h₁ a₀ sheet outer inner i l m h)

omit sheet outer inner clean h₁ r in
theorem lifted (i : Cells d) : basis u (j i) = Shadow.Screen.read d w i :=
  (a₀.basis_eq _).trans (trial₀ i)

end NR15.Flag.Aux.Copper

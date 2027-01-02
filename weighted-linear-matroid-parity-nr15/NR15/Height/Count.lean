import NR15.Height.Forest

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}

def observe (H : Form F (I → F)) (Z : List I) : D →ₗ[F] F :=
  vac.toLinearMap.comp (H.C.comp (LinearMap.mulLeft F (term F Z.reverse)))

structure Test (α : Structure I) (B : Op) (ρ : I → ℤ) (H : Form F (I → F))
    (X Z : List I) : Prop where
  live : observe H Z (raw B X) ≠ 0
  strict : ∀ Y, Below α ρ X Y → observe H Z (raw B Y) = 0

/-- A family of disjoint marked chains can be tested at independent
cut levels. Switches and forks are the only charges besides the real
cost of the whole exchange. -/
theorem count (e : Kept κ.Known b₀ m α π p s P B) (o : ∀ i, s i % 2 = 1)
    (a : Pick α X) (g : Chosen κ cut α X) (b : Blank α H) (d : Safe α B H ρ)
    (h : Legal p s H) (v : Test α B ρ H X Z) (z : Even Z.length) :
    score (beginAt κ) cut α m none ≤ 5*(weight π X + weight p Z) + excess X + 8 := by
  obtain ⟨x,u⟩ := forest e o a g b d none
  have y : observe H Z x ≠ 0 := (u.exact _ v.strict).trans_ne v.live
  have f := u.bound.prefixed (X:=Z.reverse) (by simpa using z)
  have k := f.final h y
  have r : weight p Z.reverse = weight p Z := by simp [weight]
  rw [r,budget] at k
  omega

theorem vacuum (H : Form F (I → F)) (a : Spin B) (u : B 1 = 1) (w : X.Nodup) :
    vac (H.C (raw B X)) ≠ 0 ↔ Regular (corner (physical (forestForm H B)) X) := by
  rw [raw,forestForm_vac H a u, ← criterion w,rootFlip,LinearEquiv.trans_apply,
      pairing_apply, inverse,from_empty (List.nodup_reverse.mpr w)]

def Away (α : Structure I) (Z : List I) := ∀ i ∈ Z, i ∉ α.zone

theorem observed (d : Away α Z) (u : Confined B α.zone) (H : Form F (I → F))
    (X : List I) :
    observe H Z (raw B X) = vac (H.C (raw B (X++Z))) := by
  have k : OnAxes α.zoneᶜ (term F Z.reverse) := term_in
    (fun i h => d i (List.mem_reverse.mp h))
  rw [raw,raw,List.reverse_append,
    show term F (_++_) = _ from word_append _ _ _,u.remote.product k]
  rfl


end NR15.Height

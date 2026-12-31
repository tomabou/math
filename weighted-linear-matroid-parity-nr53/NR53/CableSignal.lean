import NR53.CableFull

/-! Scalar facts about a position. The side is recorded in global leaf coordinates even across price adjustments. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}

open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}

variable [DecidableEq F] {σ : Session F I} {κ : Archive F I}

structure Signal (σ : Session F I) (o : ℕ) (a : I) : Prop where
  valid : o < σ.arg.1.1
  pos : 0 < σ.duration o
  selected : σ.address o = (σ.axes a).val
  live : σ.uncut o a ≠ 0
  price : σ.charge o a = σ.target o
  inside : ∀ i, σ.uncut o i ≠ 0 → σ.group o i
  lower : ∀ i, σ.uncut o i ≠ 0 → σ.target o ≤ σ.charge o i

def onSide (Δ : Set I) (s : I → ℤ) (a : I) := if a ∈ Δ then -s a else s a

structure Point (κ : Archive F I) (σ : Session F I) (Δ : Set I)
    (s : I → ℤ) (o : ℕ) (j a : I) : Prop extends Signal σ o a where
  validOld : o < κ.count
  area : ∀ i, κ.zone o i ↔ σ.group o i
  pivot : (κ.flags o).1 = (κ.axes j).val
  held : κ.zone o j
  unit : κ.col o j = 1
  small : ∀ i, ¬κ.zone o i → κ.col o i = 0
  length : (κ.flags o).2.2.2.1 = σ.duration o
  side : ∃ Z, Z.Nodup ∧ Exactly Δ {i | σ.group o i} Z ∧
    onSide Δ s a = s j - weight s Z

theorem Measured.point (u : Measured κ σ Δ o L π p s l j v B)
    (pos : 0 < l) (held : j ∈ L) (m : v j = 1) (small : ∀ i ∉ L, v i = 0)
    (agree : ∀ i ∈ L, s i = t i) : ∃ a, Point κ σ Δ t o j a := by
  obtain ⟨Z,a,g,_⟩ := u.fact
  have d := u.step.old
  have e := u.step.ready
  have z : weight s Z = weight t Z := by
    unfold weight
    rw [List.map_congr_left (g:=t) (fun i v => agree i ((g.exactSet i).mp v).1)]
  refine ⟨a,⟨e.valid,e.time.symm ▸ pos,g.selected,g.live,g.price,
    fun i h => (e.zone _).mpr (g.inside i h),g.lower⟩,d.valid,
    fun i => (d.area i).trans (e.zone i).symm,d.pin,(d.area _).mpr held,
    by rw [d.row,m],fun i n => by rw [d.row,small i (mt (d.area _).mpr n)],
    d.time.trans e.time.symm,Z,g.nodup,fun i => (g.exactSet i).trans
      (and_congr_left' (e.zone i).symm),?_⟩
  have u := g.inside a g.live
  have b : a ∈ Z ↔ a ∈ Δ := (g.exactSet _).trans (and_iff_right u)
  rw [← z,← agree j held,← g.side,twist,onSide,← agree a u]
  simp only [b]
end Spin

end NR53.Wedge

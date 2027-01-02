import NR53.Receipt

/-! End-of-interval pricing of the actual contacts between the
new groups. Entries within a group are treated on the child side. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge

namespace Guide
variable (g : Guide E)
def advance (p : I → ℤ) (t : ℕ) (i : I) := p i + (t:ℤ)*g.velocity i
def pullRow (c : I → F) (i : I) := c ⬝ᵥ g.vec i
def outside (B : Matrix I I F) : Matrix I I F :=
  Matrix.of fun i j => if g.point i ≠ g.point j then g.vec i ⬝ᵥ B *ᵥ g.vec j else 0

theorem outside_alt (b : Alt B) : Alt (g.outside B) := by
  apply alt_of_entries
  · intro i; simp [outside]
  · intro i j
    simp only [outside,of_apply]
    by_cases e : g.point i = g.point j
    · simp [e]
    · rw [ite_eq_left e,ite_eq_left (Ne.symm e),b.skew]

theorem add_price (p : I → ℤ) (t : ℕ) (i j : I) :
    g.advance p t i + g.advance p t j =
      p i + p j + (t:ℤ)*(g.velocity i + g.velocity j) := by
  unfold advance; ring

theorem add_base (p : I → ℤ) (u : ℤ) (t : ℕ) (i : I) :
    u - t + g.advance p t i = u + p i + (t:ℤ)*(-1+g.velocity i) := by
  unfold advance; ring

end Guide

namespace EndTime
variable (h : EndTime g S B c p u t) {d : I → ℕ} (e : g.Safe B c p u d t)
include h e

omit [Fintype V] in
theorem tariff :
    Tariff C (g.advance p t) (u-t) (matrixForm (g.outside_alt h.scene.alt)) (g.pullRow c) := by
  constructor
  · intro i
    constructor
    · intro j b
      rw [matrix_at,Guide.outside,of_apply] at b
      rw [g.add_price]
      split at b
      next n => exact ⟨e.2.2 i j n b,rfl⟩
      · exact (b rfl).elim
    · intro j
      rw [matrix_at,matrix_at,h.edge,Guide.outside,of_apply,g.add_price]
      split_ifs <;> tauto
  · intro i m
    rw [g.add_base]
    exact e.2.1 i m
  · ext i; rw [h.base,shadeRow,g.add_base]; rfl

variable [Fintype G] {s : I → ℤ} {P : G → FamilyOut F I}
  {A : G → Set (Ext F (I → F))}

theorem receipt (r : Release S g.sign A)
    (f : ∀ k, Realizes (g.advance p t) s (P k) (A k)) :
    Receipt S (Join P Set.univ) (g.advance p t) s (u-t)
      (matrixForm (g.outside_alt h.scene.alt)) (g.pullRow c) g.active := by
  refine ⟨h.tariff e,fun v => (v.bound (fun k _ => f k)).1,?_⟩
  rw [join_span,swap_parts (B := A) (fun k _ => (f k).span)]
  exact h.simultaneous r

end EndTime
end NR53.Skew.Hubs

import NR15.Cedar.Echo

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {h : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}
variable {a₀ a₁ : Entry F} {q q' : List (Entry F)}
open NR15.Vote

open NR53.Wedge.Spin
variable {θ : Bool} {α : Spin.Structure (Fin n)} {π σ : Fin n → ℤ} {P : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {x' : Refill.File F}

structure Legal (n : ℕ) (f : Replace.Packet F) : Prop where
  pos : ∀ k < f.1, 0 < (f.2.1.2 k).2.2.2.1
  named : ∀ k < f.1, ∃ i ∈ Old.area n f k, (f.2.1.2 k).1 = i.val

theorem sign (q : Taped (orderTag n f).Known θ k α π p σ P A)
    (d : k ≤ t) (e : t < k+α.nodes) : 0 < (f.2.1.2 t).2.2.2.1 ∧
    ∃ i ∈ Old.area n f t, (f.2.1.2 t).1 = i.val := by
  induction q with
  | void => simp [Spin.Structure.nodes] at e;omega
  | pair => simp [Spin.Structure.nodes] at e;omega
  | @merge o a b _ _ _ _ _ _ _ _ _ _ i j =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at e
    rcases lt_or_ge t (o+a.nodes) with h|h
    · exact i d h
    exact j h e
  | @raise o a _ _ _ _ _ l j v h _ _ pos held _ _ _ _ _ _ g ih =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at e
    rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|e
    · have u : (f.2.1.2 (o+a.nodes)).2.2.2.1 = l := g.time
      exact ⟨pos.trans_eq u.symm,j,(g.area j).mpr held,g.pin⟩
    exact ih d e
  | adjust _ _ _ ih => exact ih d e

theorem legal (v : Kept (orderTag n f).Known θ 0 α π p σ P A) (u : f.1 = α.nodes) :
    Legal n f := by
  have g (k) (d : k < f.1) := sign v.taped (Nat.zero_le k) (by rwa [Nat.zero_add,← u])
  exact ⟨fun _ h => (g _ h).1,fun _ h => (g _ h).2⟩

theorem Legal.valid (a : Legal n f) (d : Sorted n f) : Marked n f f.1 := ⟨d,a.named⟩


end NR15.Cedar

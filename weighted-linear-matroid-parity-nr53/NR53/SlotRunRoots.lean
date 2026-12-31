import NR53.RestitchSetup
import NR53.SlotRunAxes

/-! A positive record contains both axes of every original pair that it touches. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Recover Phys.Reader
open scoped Classical
variable {a : Fin n → Fin p → Prop} {root f g : Fin n → Fin n} {k : Fin n}
  {π q s t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {X : Set (Fin n)}
  {α β : Spin.Structure (Fin n)} {P₀ P₁ : FamilyOut F (Fin n)}
  {A : Form F (Fin n → F)}
  {B B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : Tagged F (Fin n) (Fin p)} {Q R : Fin n → Tagged F (Fin n) (Fin p)} {b : Bool}

open Spin Refill.Fast

structure Roots (x : Refill.File F) : Prop where
  bound : ∀ i < x.width, x.root i < x.width
  together : ∀ o < x.count, ∀ i < x.width, touches x o (x.root i) = true → touches x o i = true

set_option maxHeartbeats 900000 in
theorem cohort (d : Setup x p tip root) (w : Orders x b o α π q s P₀ B)
    (t : α.Pairs (leafTag a root tip)) :
    saturated root α.zone ∧
      ∀ k, o ≤ k → k < o+α.nodes → saturated root {i : Fin n | Selected x n k i} := by
  induction w with
  | void => exact ⟨fun _ h => h.elim,by simp only [Structure.nodes,Nat.add_zero];intro k l u;omega⟩
  | @pair _ i j _ _ _ ne =>
    obtain ⟨g,m,_⟩ := t
    have r (k) : k ∈ ({j,i} : Set (Fin n)) ↔ root k = root j := by
      constructor
      · rintro (rfl|rfl)
        · rfl
        exact m.trans g.symm
      exact fun e => or_iff_not_imp_left.mpr (fun u => d.binary k j i e (m.trans g.symm) u ne)
    exact ⟨fun k v u e => (r _).mpr (e.trans ((r _).mp v)),by simp only [Structure.nodes,Nat.add_zero];intro k l u;omega⟩
  | merge c z _ l u =>
    obtain ⟨L,h⟩ := l t.1
    obtain ⟨U,g⟩ := u t.2
    refine ⟨?_,?_⟩
    · rintro i (y|y) k e
      · exact .inl (L i y k e)
      exact .inr (U i y k e)
    intro i a b
    rw [Structure.nodes,← Nat.add_assoc] at b
    apply Or.elim (lt_or_ge i _)
    · exact h i a
    · exact fun r => g i r b
  | raise c _ _ _ _ _ _ _ _ _ entry _ ih =>
    obtain ⟨L,h⟩ := ih t
    refine ⟨L,?_⟩
    intro k y m
    rw [Structure.nodes,← Nat.add_assoc] at m
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m) with r|r
    · subst k
      exact fun i u j e => (entry.area j).mpr (L _ ((entry.area i).mp u) j e)
    exact h k y r
  | adjust _ _ _ ih => exact ih t

theorem roots (d : Setup x p tip root) (w : Orders x b 0 α π q s P₀ B)
    (t : α.Pairs (leafTag a root tip)) (e : x.count = α.nodes) : Roots x := by
  have u (i : ℕ) (h : i < x.width) : i < n := h.trans_eq d.width
  constructor
  · intro i h
    let k : Fin n := ⟨i,u i h⟩
    exact (d.label k).trans_lt ((root k).isLt.trans_eq d.width.symm)
  intro o l i h r
  let k : Fin n := ⟨i,u i h⟩
  have y : Selected x n o (root k) := by
    change touches x o (root k).val = true
    rw [← d.label];exact r
  exact (cohort d w t).2 o (Nat.zero_le _) (by simpa [← e] using l) _ y k (d.fixed k).symm

end NR53.Branched.Restitch.Slim

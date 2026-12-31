import Rank2.Internal.BankDevice

/-! Coupling of scalar work and persistent storage. The size bound for
a newly created table follows from the work done on that execution.
It does not depend on any syntactic bound on unexecuted branches. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Bank
open Finset
variable {N : ℕ}

def Valid {α β : Type} (N : ℕ) (R : α → β → Prop) (x : Run α) (y : Run β) :=
  y.work ≤ N → R x.val y.val ∧ x.work ≤ fee N*y.work ∧ x.peak ≤ y.peak

namespace Valid
variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
  {x : Run α} {y : Run β} {a : α} {b : β}

theorem pure (h : R a b) : Valid N R (.pure a) (.pure b) := fun _ =>
  ⟨h,Nat.zero_le _,le_rfl⟩

theorem step (h : R a b) (w k : ℕ) : Valid N R (.step a w k) (.step b w k) :=
  fun _ => ⟨h,Nat.le_mul_of_pos_left _ (fee_pos _),le_rfl⟩

theorem bind {f : α → Run γ} {g : β → Run δ} (h : Valid N R x y)
    (hc : ∀ a b, R a b → Valid N S (f a) (g b)) :
    Valid N S (x.bind f) (y.bind g) := by
  intro hu
  rw [Run.bind_work] at hu
  obtain ⟨hr,hw,hh⟩ := h (by omega)
  obtain ⟨hs,hw',hh'⟩ := hc _ _ hr (by omega)
  exact ⟨hs,(Nat.add_le_add hw hw').trans_eq (Nat.mul_add ..).symm,max_le_max hh hh'⟩

theorem tick {x : Run α} {y : Run β} (h : Valid N R x y) :
    Valid N R ((Run.step ()).bind fun _ => x) ((Run.step ()).bind fun _ => y) :=
  (step (R := Eq) rfl 1 0).bind fun _ _ _ => h

variable {K I : Type} {A : Wire} {v : Array I (Device A K)} {z : I → A K}

theorem read (h : Agrees N (Table I A) v z) (i : I) :
    Valid N (Agrees N A) (v.read i) (.step (z i)) := by
  intro _
  have ht := Nat.size_le_size h.1
  refine ⟨h.2 i,?_,(Array.read_cost _ _).2.le⟩
  rw [(Array.read_cost _ _).1]
  change _ ≤ fee N * 1
  unfold fee
  omega

theorem write [DecidableEq I] (hv : Agrees N (Table I A) v z) (i : I)
    {a : Device A K} {b : A K} (h : Agrees N A a b) :
    Valid N (Agrees N (Table I A)) (v.write i a) (.step (Function.update z i b)) := by
  intro _
  have ht := Nat.size_le_size hv.1
  refine ⟨⟨hv.1,fun j => ?_⟩,?_,(Array.write_cost _ _ _).2.le⟩
  · simp only [Array.read_write,Run.step,Function.update_apply]
    split
    · exact h
    · exact hv.2 j
  rw [(Array.write_cost _ _ _).1]
  change _ ≤ fee N * 1
  unfold fee
  omega

theorem tab [Fintype I] {f : I → Run (Device A K)} {g : I → Run (A K)}
    (h : ∀ i, Valid N (Agrees N A) (f i) (g i)) :
    Valid N (Agrees N (Table I A)) (Array.create f) (Run.tab g) := by
  intro hw
  have hc : Nat.card I ≤ N := by
    rw [show Nat.card I = ∑ _ : I, (1 : ℕ) by simp [Nat.card_eq_fintype_card]]
    exact (sum_le_sum (fun i _ => show 1 ≤ (g i).work+2 by omega)).trans hw
  have hi : ∀ i, (g i).work ≤ N := by
    intro i
    refine (Nat.le_add_right _ 2).trans (le_trans ?_ hw)
    exact single_le_sum (f := fun j => (g j).work+2) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
  refine ⟨⟨hc,fun i => ?_⟩,Array.create_cost (w := fun i => (g i).work) hc
    (fun i => (h i (hi i)).2.1) (fun i => ?_)⟩
  · rw [Array.read_create]; exact (h i (hi i)).1
  · exact (h i (hi i)).2.2.trans (le_sup (f := fun j => (g j).peak) (mem_univ _))

end Valid
end Rank2.Bank

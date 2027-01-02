import NR15.Marks.Panel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Marks

open NR53 NR53.Branched NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested
open NR53.Repair.Actual.Middle.Veil
open NR15.Flag NR15.Flag.Tail NR15.Root.Solo.Relaunch
open Finset
open scoped symmDiff Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {p n r : ℕ} {S S₀ : Selection r} {u : S ⊆ S₀}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {a : Layout p S n} {c : Upper (Fin n)}
  {θ φ : Fin n → Fin n} {Δ : Set (Fin n)} {L : List (Fin n)}
  {J K H Z X Y : Selection p} {x y z w g h d : Mem Bool} {v : Addr}

theorem sum_mem (X : Selection p) :
    (∑ i : Fin p, if i ∈ X then (1:ℕ) else 0) = X.card := by
  rw [← card_filter]
  simp

theorem volume_eq (p : ℕ) (x y : Mem Bool) :
    volume p x y = distance (oldMark p x) (oldMark p y) := by
  unfold volume totalN
  rw [← changed_card,change_eq,← sum_mem]
  refine sum_congr rfl fun i _ => ?_
  simp only [mem_symmDiff,mem]
  cases x i.val <;> cases y i.val <;> decide

theorem eligible_eq (p : ℕ) (x y z : Mem Bool) :
    eligible p x y z = #(candidates (oldMark p x) (oldMark p y) (oldMark p z)) := by
  unfold eligible totalN
  rw [← sum_mem]
  refine sum_congr rfl fun i _ => ?_
  simp only [Tail.candidates,change_eq,mem_inter,mem_symmDiff,mem]
  cases x i.val <;> cases y i.val <;> cases z i.val <;> decide

theorem axes_eq (a : Layout p S n) (Z W : Selection p) :
    (axes a Z W).toFinset = ((Z ∆ W) ×ˢ (univ : Finset Bool)).image a.leg := by
  ext i
  rw [Set.mem_toFinset,mem_image]
  simp only [mem_product,mem_univ,and_true]
  exact ⟨fun ⟨j,u,b,w⟩ => ⟨(j,b),u,w⟩,fun ⟨⟨j,b⟩,u,w⟩ => ⟨j,u,b,w⟩⟩

theorem axes_card (a : Layout p S n) (Z W : Selection p) :
    (axes a Z W).toFinset.card ≤ 2 * distance Z W := by
  rw [axes_eq,← changed_card,change_eq,mul_comm]
  refine le_trans card_image_le ?_
  rw [card_product]
  exact le_rfl

theorem spent (K Z H : Selection p) :
    distance Z (align K Z H) ≤ H.card := by
  rw [← changed_card,change_eq]
  exact card_le_card (fun _ v => listed v)

theorem axes_volume (a : Layout p S n) (x y z g : Mem Bool) :
    (axes a (oldMark p z) (oldMark p (notify p x y z g))).toFinset.card ≤
      2 * volume p x y := by
  rw [notified,inspected,volume_eq]
  refine (axes_card ..).trans (Nat.mul_le_mul_left 2 ((spent ..).trans ?_))
  rw [← changed_card]
  exact card_le_card inter_subset_left


end NR15.Marks

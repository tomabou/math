import FastLDMI.TS2.Buckets.Gather

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Compress
noncomputable section
namespace Buckets

open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le restrict_val restrict_time)
variable {V : Type} [DecidableEq V] {n l j k : ℕ} {L M : List V}
    {w : V → ℕ} {D : Finset V} {x y : V} {d : Axis V}


def sort (n : ℕ) (L : List V) (w : V → ℕ) := do
  let b ← bins n L w
  gather b n le_rfl

structure Sorted (D : Finset V) (w : V → ℕ) (M : List V) : Prop where
  uniq : M.Nodup
  sorted : M.Pairwise fun i j => w j ≤ w i
  support : M.toFinset = D

theorem Sorted.length (r : Sorted D w L) : L.length = D.card :=
  (List.toFinset_card_of_nodup r.uniq).symm.trans (congrArg Finset.card r.support)

theorem Sorted.mem (r : Sorted D w L) : x ∈ L ↔ x ∈ D := by
  rw [←r.support,List.mem_toFinset]

theorem sort_ok (u : L.Nodup) (h : ∀ i ∈ L, w i < n) :
    Sorted L.toFinset w (sort n L w).val ∧
      (sort n L w).time ≤ 14 + n*23 + L.length*49 := by
  have r := gather_ok u w (show n ≤ n from le_rfl)
  have v : Sorted L.toFinset w (sort n L w).val := by
    refine ⟨r.uniq,r.sorted,?_⟩
    ext i
    rw [List.mem_toFinset,List.mem_toFinset,sort,bind_val,r.support]
    exact ⟨And.left,fun m => ⟨m,h _ m⟩⟩
  refine ⟨v,?_⟩
  have x := bins_time n L w
  have y := gather_time (bins n L w).val (show n ≤ n from le_rfl)
  change _ ≤ 5+n*18+(sort n L w).val.length*12 at y
  rw [v.length,List.toFinset_card_of_nodup u] at y
  rw [sort,bind_time]
  omega

theorem sort_time (n : ℕ) (u : L.Nodup) (w : V → ℕ) :
    (sort n L w).time ≤ 14 + n*23 + L.length*49 := by
  have r := gather_ok u w (show n ≤ n from le_rfl)
  have x := bins_time n L w
  have y := gather_time (bins n L w).val (show n ≤ n from le_rfl)
  have z := Finset.card_le_card (s := (gather (bins n L w).val n le_rfl).val.toFinset)
    (t := L.toFinset) (fun i h => List.mem_toFinset.mpr
      ((r.support i).mp (List.mem_toFinset.mp h)).1)
  rw [List.toFinset_card_of_nodup r.uniq,List.toFinset_card_of_nodup u] at z
  rw [sort,bind_time]
  omega

end Buckets

end
end FastLDMI.TS2

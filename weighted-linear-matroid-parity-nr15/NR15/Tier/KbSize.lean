import NR15.Tier.KaScreen
import NR15.Tier.GqUpper
import NR15.Tier.JfAck
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {F : Type} [Field F] [DecidableEq F] {J : Type*} {U : J → ℝ}
variable {u : Supply F} {live : Mem Bool} {n : ℕ}

open Packing
theorem shade_count (u : Supply F) :
    (enumerate u.2.1 u.1.1).1 = (shade u.1.1 u).card :=
  ((enumerate_spec u.2.1 u.1.1).named (P:=shade u.1.1 u)
    (fun _ => by simp [shade]) rfl).1

theorem shade_rows (u : Supply F) (live : Mem Bool) :
    marked (stock u live).board = shade u.1.1 u := by
  ext i
  erw [marked,shade,mem_filter,mem_filter,((stock u live).board_read i).2.2]
  rfl

theorem stock_volume (h : Plan u.1.1 u) (live : Mem Bool) :
    (stock u live).volume = h.volume := by
  change (enumerate u.2.1 u.1.1).1 + u.1.2.1 + 1 = _
  rw [shade_count]
  exact (Fir.size h.laminar h.halves).symm

theorem table_at {a b : Fin u.1.1} (q : color u a = true) :
    (stock u live).table a.val b.val = (stock u live).cell a.val b.val := by
  let v := stock u live
  have p : Listed v.2.2 (fun i : Fin u.1.1 => color u i = true) :=
    listed u.2.1 (fun _ => Iff.rfl)
  obtain ⟨k,e⟩ := p.address (i:=a) q
  change v.table _ _ = v.cell _ _
  erw [Stock.table,tab_in _ _ a.isLt,Stock.grid,rectangle_in _ k b.isLt,e]

variable {s : ℝ} {solve : Book.Solver F} {c : ℕ}

theorem paid_root (a : J → Supply F × Mem Bool) (p : ∀ j, Plan (a j).1.1.1 (a j).1)
    (e : 2 < s) (l : ∀ j, (stock (a j).1 (a j).2).launch.Allowed solve s
      ((p j).forest none) c) :
    Paid F a (fun j => ((stock (a j).1 (a j).2).launch.answer solve))
      (fun j => tariff s (p j).volume ((p j).forest none).N
        ((stock (a j).1 (a j).2).launch.total solve)) := by
  let z := fun j => (p j).forest none
  let x := fun j => stock (a j).1 (a j).2
  let t := fun j => tariff s (z j).m (z j).N ((x j).launch.total solve)
  have m (j : J) : (z j).m = (shade (a j).1.1.1 (a j).1).card + (a j).1.1.2.1 + 1 :=
    Fir.size (p j).laminar (p j).halves
  have n (j : J) : (a j).1.1.1 ≤ (z j).N := (l j).axes
  have g (j : J) : (((z j).N+1:ℝ)*((z j).m+1:ℝ)) ≤ t j := by
    exact_mod_cast tower e (z j).m (z j).N ((x j).launch.total solve)
  have b (j : J) : 1 ≤ t j :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (funded e ..)
  have d (j : J) : ((a j).1.1.1:ℝ) ≤ t j :=
    (Nat.cast_le.mpr (n j)).trans ((le_add_of_nonneg_right zero_le_one).trans (funded e ..))

  have w (j : J) : ((x j).2.2.1:ℝ) ≤ ((z j).m:ℝ)+1 := by
    change (((enumerate (a j).1.2.1 (a j).1.1.1).1):ℝ) ≤ _
    rw [shade_count,m]
    norm_cast
    omega
  refine (paid_stock a b d ?_).seq ((Stock.paid_launch x b d ?_ ?_).seq
    (Launch.paid_of _ _ e z l))
  · intro j
    rw [mul_comm]
    apply le_trans _ (g j)
    apply mul_le_mul (add_le_add_left (Nat.cast_le.mpr (n j)) _) _ (by positivity) (by positivity)
    rw [m]
    norm_cast
    omega
  · intro j
    exact (w j).trans ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (g j))
  intro j
  rw [mul_comm]
  apply le_trans _ (g j)
  exact mul_le_mul ((Nat.cast_le.mpr (n j)).trans (le_add_of_nonneg_right zero_le_one))
    (w j) (by positivity) (by positivity)

end NR53.Recovery.Mid.Fir

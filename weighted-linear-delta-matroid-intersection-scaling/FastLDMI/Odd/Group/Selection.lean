import FastLDMI.Odd.Group.Cover

/-!
# Compact row and column indices

The input mask is scanned once. Quadratic work is applied only
to the selected items.
-/

namespace FastLDMI.Odd.Group
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {S : Fin p → Flags d} {i j k : Fin p} {x : Fin d} {D : Flags d}
  {P : Problem K d p} {s : Seed} {bank : Bank}

theorem compact_mono (D : Flags d) : Monotone (compact D).value.index := by
  have h := (freeze_spec (gather D (List.finRange d)).value).1
  change (compact D).value = _ at h
  rw [h]
  change Monotone (gather D (List.finRange d)).value.items.get
  rw [(gather_spec _ _).1]
  exact (show StrictMono ((List.finRange d).filter D).get from
    fun _ _ y => List.pairwise_iff_get.mp ((List.pairwise_lt_finRange d).filter D) _ _ y).monotone

theorem compact_le (D : Flags d) :
    (compact D).cost ≤ 32*(d+1)+16*d*(compact D).value.size := by
  let a := gather D (List.finRange d)
  have c := (freeze_spec a.value).2
  have t := (freeze_spec a.value).1
  have x : (compact D).value.size = a.value.items.length :=
    congrArg Selection.size t
  have y := (compact_chosen D).le
  rw [x] at y ⊢
  have e : a.cost = 5+14*d := by unfold a; rw [(gather_spec ..).2,List.length_finRange]
  change 1+1+a.cost+1+(freeze a.value).cost ≤ _
  unfold loopCost at c
  nlinarith

def bucket (l : Fin p → Fin p) (j : Fin p) : Flags p := fun i => decide (l i = j)

def rows (l : Fin p → Fin p) (j : Fin p) := (compact (bucket l j)).value

def axes (S : Fin p → Flags d) (l : Fin p → Fin p) (j : Fin p) :=
  (compact (active S l j)).value

theorem axes_le (S : Fin p → Flags d) (l : Fin p → Fin p) (j : Fin p) :
    (axes S l j).size ≤ d := (compact_chosen _).le

theorem rows_le (l : Fin p → Fin p) (j : Fin p) : (rows l j).size ≤ p :=
  (compact_chosen _).le

theorem row_tag (l : Fin p → Fin p) (j : Fin p) (u : Fin (rows l j).size) :
    l ((rows l j).index u) = j := by
  have e : (rows l j).index u ∈ mask (bucket l j) :=
    ((compact_chosen _).range _).mpr ⟨u,rfl⟩
  simpa [bucket] using e

theorem row_present (l : Fin p → Fin p) (i : Fin p) :
    ∃ u, (rows l (l i)).index u = i :=
  ((compact_chosen (bucket l (l i))).range i).mp (by simp [bucket])

theorem total_rows (l : Fin p → Fin p) : ∑ j, (rows l j).size = p := by
  have e (j) : (rows l j).size = (univ.filter fun i => l i = j).card := by
    rw [rows,(compact_chosen _).card]
    simp [mask,bucket]
  simp_rw [e]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem Ordered.total (o : Ordered S) (U : Finset (Fin d))
    (v : ∀ i, mask (S i) ⊆ U) :
    ∑ j, (axes S (leader S) j).size ≤ U.card*(Scaling.bits d+1) := by
  simp only [axes,(compact_chosen _).card]
  exact o.budget U v

end
end FastLDMI.Odd.Group

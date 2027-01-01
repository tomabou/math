import FastLDMI.Odd.Group.Leader

/-!
# The total width of all groups

One axis occurs in at most one selected mask in each dyadic
size class. This estimate concerns only the union of the request
supports, even in a much larger physical table.
-/

namespace FastLDMI.Odd.Group
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {S : Fin p → Flags d} {i j k : Fin p} {x : Fin d} {D : Flags d}
  {P : Problem K d p} {s : Seed} {bank : Bank}
open Scaling

theorem no_leader (h : (info (S i)).anchor = none) : leader S i = i := by
  refine (greatest S i).witness.resolve_right ?_
  intro e
  obtain ⟨_,x,y,_⟩ := accepts_iff.mp e
  simp [h] at y

theorem Ordered.maximum (o : Ordered S) (h : leader S i = j)
    (s : mask (S j) ⊆ mask (S k)) (b : band (S k) = band (S j))
    (n : (mask (S j)).Nonempty) : k ≤ j := by
  subst j
  cases t : (info (S i)).anchor with
  | none =>
    rw [no_leader t,no_anchor t] at n
    simp at n
  | some x =>
    exact (greatest S i).largest k (by simp) (accepts_iff.mpr
      ⟨b.trans (same_band S i),x,t,s (o.contains i (anchor_mem t))⟩)

theorem Ordered.stable (o : Ordered S) (i : Fin p) :
    leader S (leader S i) = leader S i := by
  apply le_antisymm _ (greatest S (leader S i)).above
  by_cases n : (mask (S (leader S i))).Nonempty
  · exact o.maximum rfl (o.contains _) (same_band S _) n
  have t : (info (S (leader S i))).anchor = none := by
    cases u : (info (S (leader S i))).anchor with
    | none => rfl
    | some x => exact (n ⟨x,anchor_mem u⟩).elim
  exact (no_leader t).le

def active (S : Fin p → Flags d) (l : Fin p → Fin p) (j : Fin p) : Flags d :=
  fun x => decide (l j = j) && S j x

theorem active_iff : x ∈ mask (active S (leader S) j) ↔ leader S j = j ∧ x ∈ mask (S j) := by
  simp [active]

theorem Ordered.selected (o : Ordered S) (i : Fin p) :
    mask (S i) ⊆ mask (active S (leader S) (leader S i)) :=
  fun _ e => active_iff.mpr ⟨o.stable i,o.contains i e⟩

theorem Ordered.unique (o : Ordered S) (u : x ∈ mask (active S (leader S) i))
    (v : x ∈ mask (active S (leader S) j)) (b : band (S i) = band (S j))
    (e : i ≤ j) : i = j := by
  obtain ⟨h,c⟩ := active_iff.mp u
  obtain ⟨_,d⟩ := active_iff.mp v
  have sub := (o i j e).resolve_right (fun y => disjoint_left.mp y c d)
  exact le_antisymm e (o.maximum h sub b.symm ⟨_,c⟩)

theorem Ordered.times (o : Ordered S) (x : Fin d) :
    (univ.filter fun j => x ∈ mask (active S (leader S) j)).card ≤ bits d+1 := by
  rw [← Nat.card_Iic]
  apply card_le_card_of_injOn (fun i => band (S i))
  · intro i _
    exact mem_Iic.mpr (info_ok _).small
  · intro i hi j hj t
    have u : x ∈ mask (active S (leader S) i) := by simpa using hi
    have v : x ∈ mask (active S (leader S) j) := by simpa using hj
    rcases le_total i j with e|e
    · exact o.unique u v t e
    · exact (o.unique v u t.symm e).symm

theorem Ordered.budget (o : Ordered S) (U : Finset (Fin d))
    (v : ∀ i, mask (S i) ⊆ U) :
    ∑ i, (mask (active S (leader S) i)).card ≤ U.card*(bits d+1) := by
  have w (i) : U.filter (fun x => x ∈ mask (active S (leader S) i)) =
      mask (active S (leader S) i) := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun a => v i (active_iff.mp a).2))
  have a (i) : (mask (active S (leader S) i)).card =
      ∑ x ∈ U, if x ∈ mask (active S (leader S) i) then 1 else 0 := by
    rw [sum_boole,w,Nat.cast_id]
  simp_rw [a]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ U, (bits d+1) := by
      apply sum_le_sum
      intro x _
      rw [sum_boole,Nat.cast_id]
      exact o.times x
    _ = _ := by simp

end
end FastLDMI.Odd.Group

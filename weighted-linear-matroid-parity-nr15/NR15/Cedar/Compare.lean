import NR15.Cedar.Match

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
  {S : Set (Fin n)} {hh : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}
variable {a₀ a₁ : Entry F} {q q' : List (Entry F)}
open NR15.Vote

open NR53.Wedge.Spin
variable {θ : Bool} {α : Spin.Structure (Fin n)} {π σ : Fin n → ℤ} {P : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {x' : Refill.File F}
open NR53.Branched.Restitch
variable {e : Fin m ↪ Fin n} {G : Set (Fin n)} {ρ : ℕ → Fin n → ℕ}

theorem compare [NeZero n] (u : Restitch.Ordering x n ρ)
    (a : ρ 0 i ≤ ρ 0 j ↔ i ≤ j) (c : k ≤ x.count) :
    ρ k i ≤ ρ k j ↔ Vote.rank x n k i ≤ Vote.rank x n k j := by
  induction k with
  | zero =>
    rw [rank_zero,rank_zero];exact a
  | succ k ih =>
    have w : k < x.count := c
    by_cases y : LateAt x n k i ↔ LateAt x n k j
    · rw [same_rank w y,← ih w.le]
      constructor
      · exact fun d => le_of_not_gt (fun z => d.not_gt (u.same k w j i y.symm z))
      intro d
      rcases lt_or_eq_of_le d with d|d
      · exact (u.same k w i j y d).le
      rw [u.inj _ w.le d]
    by_cases t : LateAt x n k i
    · have p : ¬LateAt x n k j := fun p => y (iff_of_true t p)
      exact iff_of_false (u.later k w j i p t).not_ge (order_ne w p t).not_ge
    have p : LateAt x n k j := by by_contra m;exact y (iff_of_false t m)
    exact iff_of_true (u.later k w i j t p).le (order_ne w t p).le

theorem ranked [NeZero m] (v : Played (orderTag n f) G π)
    (w : Crop.Slots e (orderTag n f) (Refill.tag x m))
    (u : G ⊆ Set.range e) (p : ∀ i, e i ∈ G → x.table.2 i.val = π (e i))
    (a : StrictMono e) (d : Legal m x.tape) : Vote.Rated x m := by
  apply rank_of_wins
  · have b := Vote.better v w u p
    have c := v.ordering w u p
    intro k t j g i m r y
    have o := b _ t _ g _ m r y
    refine ⟨o.1,fun x₀ => ⟨(o.2 x₀).1,fun h => ?_⟩⟩
    refine (compare (i:=i) (j:=j) c ?_ t.le).mp ((o.2 x₀).2 h)
    change tab 0 n id (e i).val ≤ tab 0 n id (e j).val ↔ _
    rw [tab_in _ _ (e i).isLt,tab_in _ _ (e j).isLt]
    exact a.le_iff_le
  intro k h
  obtain ⟨i,_,v⟩ := d.named k h
  exact ⟨i,v⟩


end NR15.Cedar

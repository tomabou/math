import FastLDMI.Window.Cost.Net

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Cost

theorem anchors (a : Booked C z E D κ) : (∑ i, anchor C z i) ≤ spent C z := by
  let X := (univ : Finset V).filter fun i => seekHub C i ∧ z.on (C.past.hub i)
  have f (i : V) (m : i ∈ X) :
      C.now.hub (C.past.hub i) = i ∧ weightOf C z (C.past.hub i) ≥ 1 := by
    obtain ⟨x,e⟩ := (mem_filter.mp m).2
    simp only [seekHub,Bool.and_eq_true,decide_eq_true_eq] at x
    refine ⟨x.2,spent_on e ?_⟩
    rw [a.past.hub] at e ⊢
    rw [a.same (a.opens.proper.fix _)]
    exact x.1
  have j : Set.InjOn C.past.hub X := by
    intro i x k y p
    rw [← (f i x).1,← (f k y).1,p]
  have b := sum_le_sum (s := X) (f := fun _ => 1)
    (g := fun i => weightOf C z (C.past.hub i)) fun i x => (f i x).2
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← sum_image j] at b
  simp only [anchor,Finset.sum_boole,Nat.cast_id]
  exact b.trans (sum_le_sum_of_subset (subset_univ _))

theorem delay_le (a : Booked C z E D κ) (s : State V K) (q : V → ℤ) (k : V → ℕ) :
    let N := Fintype.card V
    delay D C z s q k ≤ 5*N+N*spent C z+∑ j, dormant D s q k j :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (anchors a)) _) _

end Cost

end
end FastLDMI.Gliding

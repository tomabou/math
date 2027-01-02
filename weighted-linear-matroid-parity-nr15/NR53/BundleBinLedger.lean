import NR53.BundleReachVolume
import NR53.ReserveBinCharge

/-! Compare costs of duplicate-free sublists with the corresponding full bucket. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {ZZ : I → Pause F} {A₂ : I → Sides} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}
variable {ptr : Head.Pointers} {u₀' : Shelf} {q₁ : Index}
variable {Z : I → Mem Bool} {A₁ : I → Inbox} {c₀ : X → Reserve.Config F}
variable {v₀ : X → Badge} {r₀ : X → Mem ℕ} {e₀ : X → Reserve.Event} {b₂ : X → Mem Bool}
  {h₀ : X → Inbox} {y₂ : X → ℕ} {b₃ : X → Data F} {m₂ : X → Splice.Settings F}
open Finset
variable {q₂ : Index} {u₂ : ℕ → ℕ × ℕ}
variable {dₐ : Alarm.Record} {Dₐ : I → Alarm.Record} {Wₐ : I → Shelf}
variable {dᵦ : Ids} {j₂ : ℕ} {rᵦ : Mem ℕ}

theorem Simple.expense_le (a : Simple d) (e : ∀ i, occurs d i → occurs dᵦ i)
    (u : ℕ → ℕ) : NR53.Tape.expense d u ≤ NR53.Tape.expense dᵦ u := by
  have h : Set.InjOn d.2 (range d.1) :=
    fun i f j g v => a i (mem_range.mp f) j (mem_range.mp g) v
  have y : (range d.1).image d.2 ⊆ (range dᵦ.1).image dᵦ.2 := by
    intro j t
    obtain ⟨i,a₀,rfl⟩ := mem_image.mp t
    obtain ⟨k,b₀,c₀⟩ := e _ ⟨i,mem_range.mp a₀,rfl⟩
    exact mem_image.mpr ⟨k,mem_range.mpr b₀,c₀⟩
  calc
    _ = ∑ i ∈ (range d.1).image d.2, u i := (sum_image h).symm
    _ ≤ ∑ i ∈ (range dᵦ.1).image dᵦ.2, u i := sum_le_sum_of_subset y
    _ ≤ _ := by
      unfold NR53.Tape.expense
      generalize range dᵦ.1 = W
      induction W using Finset.induction_on with
      | empty => simp
      | @insert i s l ih =>
        rw [image_insert,sum_insert l]
        by_cases r : dᵦ.2 i ∈ s.image dᵦ.2
        · rw [insert_eq_of_mem r]
          exact ih.trans (Nat.le_add_left ..)
        rw [sum_insert r]
        exact Nat.add_le_add_left ih _

theorem count_lit {d : Ids}
    (c : Reserve.Config F) (y : Mem Bool) (e : ∀ i, occurs d i → y i = true) :
    d.1 ≤ NR53.Tape.expense d (localCost c y) := by
  calc
    _ = ∑ _ ∈ range d.1, (1:ℕ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i f
      rw [localCost,ite_eq_left (e _ ⟨i,mem_range.mp f,rfl⟩)]
      unfold Reserve.count
      split <;> omega

/-! Monotone partial sums for all opening queries, charging each adjacency only at its own bucket. -/
def partialFee (q : Index) (c : Reserve.Config F) (y : Mem Bool) (d : Ids) :=
  NR53.Tape.expense d (fun i => degree q (i+1) + localCost c y i)

def frontFee (q : Index) (c : Reserve.Config F) (y : Mem Bool) (r : Mem ℕ) (k : ℕ) :=
  ∑ j ∈ range k, partialFee q c y (calendar c r j)

theorem partialFee_sum (q : Index) (c : Reserve.Config F) (y : Mem Bool) (d : Ids) :
    partialFee q c y d = NR53.Tape.expense d (fun i => degree q (i+1)) +
      NR53.Tape.expense d (localCost c y) := by
  simp [partialFee,NR53.Tape.expense,sum_add_distrib]

theorem partialFee_mono (e : Evolves q q₁) (c : Reserve.Config F) (y : Mem Bool) (d : Ids) :
    partialFee q c y d ≤ partialFee q₁ c y d := by
  obtain ⟨_,v⟩ := e.more
  unfold partialFee NR53.Tape.expense
  exact sum_le_sum (fun i _ => Nat.add_le_add_right (v.bigger (d.2 i + 1)) _)

theorem frontFee_mono (e : Evolves q q₁) (c : Reserve.Config F) (y : Mem Bool) (r : Mem ℕ)
    (u : n ≤ m) : frontFee q c y r n ≤ frontFee q₁ c y r m := by
  apply le_trans _ (sum_le_sum_of_subset (range_mono u) (f:=fun i => partialFee q₁ c y (calendar c r i)))
  exact sum_le_sum fun _ _ => partialFee_mono e _ _ _

theorem frontFee_next (e : Evolves q q₁) (c : Reserve.Config F) (y : Mem Bool) (r : Mem ℕ) (j : ℕ) :
    frontFee q c y r j + partialFee q c y (calendar c r j) ≤ frontFee q₁ c y r (j+1) := by
  rw [frontFee,← sum_range_succ (f:=fun i => partialFee q c y (calendar c r i))]
  exact frontFee_mono e c y r le_rfl

theorem frontFee_le (v : More base q t) (c : Reserve.Config F) (y : Mem Bool)
    (r : Mem ℕ) (k : ℕ) : frontFee q c y r k ≤ t + lightCost c y := by
  apply (bins_expense (clockOf c r) c.2.2.1 (range k)
    (fun i => degree q (i+1) + localCost c y i)).trans
  rw [sum_add_distrib]
  refine Nat.add_le_add ?_ le_rfl
  have a := sum_degree v ((range c.2.2.1).image (fun i => i+1))
  rw [sum_image (by exact fun i _ j _ g => Nat.succ.inj g)] at a
  exact a

end NR53.Reserve.Bundle

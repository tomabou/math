import NR15.Flag.LaneFixed
import NR15.Flag.LaneSlice

/-! One stage has a contiguous set of users for each source.
The interval proofs are independent of the actual value of the
coefficient, including zero and cancellation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}

variable {z : Meta F} {kind : ℕ} {key : ℕ → ℕ}

def ordered (z : Meta F) (n : ℕ) (key : ℕ → ℕ) :=
  ∀ i < n, ∀ j < n, ∀ k < n, i ≤ k → k ≤ j → ∀ b,
    z.1.2.2.1 (key i) = b+1 → z.1.2.2.1 (key j) = b+1 → z.1.2.2.1 (key k) = b+1
def rising (z : Meta F) (n : ℕ) (key : ℕ → ℕ) :=
  ∀ i j, i ≤ j → j < n → rate z.1 (key i) ≤ rate z.1 (key j)
def sorted (z : Meta F) (kind n : ℕ) (key : ℕ → ℕ) :=
  (kind = 0 → ordered z n key) ∧ (kind ≠ 0 → rising z n key)

def chain (z : Meta F) (kind L t n : ℕ) (key : ℕ → ℕ) :=
  ∀ i < n, ∀ j < n, ∀ k < n, i ≤ k → k ≤ j →
    (event z kind L t (key i)).1 → (event z kind L t (key j)).1 →
    (event z kind L t (key i)).2.1 = (event z kind L t (key j)).2.1 →
    (event z kind L t (key k)).1 ∧
      (event z kind L t (key k)).2.1 = (event z kind L t (key j)).2.1

theorem order_chain (o : ordered z n key) : chain z 0 L t n key := by
  intro i a j b k c u w
  simp only [event,ite_true,orderEvent,decide_eq_true_eq,pack,Nat.add_right_inj]
  rintro ⟨p,q,_⟩ ⟨r,s,m,h⟩ e
  have x := Ratio.unique q s e
  rw [x] at p
  have f := o i a j b k c u w _ p r
  have l : slot z.1 (key k) = slot z.1 (key j) := by
    rw [slot,f,Nat.add_sub_cancel]
  unfold orderHit
  dsimp only
  rw [l]
  exact ⟨⟨f,s,m,h⟩,rfl⟩

theorem pivot_chain (o : rising z n key) : chain z 1 L t n key := by
  intro i _ j b k c u w
  simp only [event,pivotEvent,decide_eq_true_eq,show (1:ℕ) ≠ 0 from by decide,
    ite_false,ite_true, and_true,true_implies]
  exact fun p q => ⟨p.1.trans (o _ _ u c),(o _ _ w b).trans q.2⟩

theorem price_chain (o : rising z n key) : chain z (l+2) L t n key := by
  intro i _ j b k c u w
  simp only [event,priceEvent,decide_eq_true_eq,show l+2 ≠ 0 from by omega,
    show l+2 ≠ 1 from by omega,ite_false,and_true,true_implies]
  rintro ⟨_,_,_,h⟩ ⟨p,q,r,d⟩
  exact ⟨p,q,r,le_antisymm ((o _ _ w b).trans_eq d) (h.symm.trans_le (o _ _ u c))⟩

theorem chained (s : sorted z kind n key) : chain z kind L t n key := by
  rcases kind with _|(_|l)
  · exact order_chain (s.1 rfl)
  · exact pivot_chain (s.2 (by omega))
  exact price_chain (s.2 (by omega))

end NR15.Flag.Lane

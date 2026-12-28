import GMP.Queries.Epoch.TariffStep

/-!
# Total charges and the unopened suffix

Include a final fictitious boundary as an upper bound. It can pay
for the initial opening. No operations at that boundary are executed.
-/

namespace GMP.Queries.Epoch

open Stack Finset

variable {p : Ledger} {D : Design} {T i : ℕ}

theorem Regular.total (r : Regular p) (n : Nested D.branch D.width p.width) (T : ℕ) :
    (D.layer p).total T ≤ T*D.day + (T/D.width)*D.event + p.total T +
       (T/p.width)*(D.marks*p.cash) := by
  calc
    _ ≤ ∑ i ∈ range T, (D.day + pulse D.width i*D.event +
        (p.step i).fixed + pulse p.width i*(D.marks*p.cash)) :=
      sum_le_sum (fun i _ => r.charge n i)
    _ = _ := by simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,pulse_mul_sum,
      Ledger.total]

theorem leaf_total (M i c r shift T : ℕ) :
    (leaf M i c r shift).total T = T*(1+1+shift+2) := by
  simp [Ledger.total,leaf,replacement,Leaf.scanFee]

def Ledger.left (p : Ledger) (T i : ℕ) := p.total (T-1) - p.total i

theorem Ledger.increasing (p : Ledger) : Monotone p.total := by
  intro i j h
  exact sum_le_sum_of_subset (range_mono h)

theorem Ledger.advance (p : Ledger) (h : i+1 < T) :
    (p.step i).fixed + p.left T (i+1) = p.left T i := by
  have l := p.increasing (show i+1 ≤ T-1 by omega)
  have e : p.total (i+1) = p.total i+(p.step i).fixed := sum_range_succ _ _
  rw [Ledger.left,Ledger.left]
  omega

theorem Regular.entry (r : Regular p) (h : p.width = T) :
    (p.bill 0).wake.fixed + p.left T 0 ≤ p.total T := by
  have pos := r.positive
  rw [h] at pos
  have e : T-1+1 = T := by omega
  have pay := r.base (T-1)
  have flag : pulse p.width (T-1) = 1 := by simp [pulse,h,e]
  rw [flag,Nat.one_mul,Ledger.base] at pay
  have last : p.total T = p.total (T-1)+(p.step (T-1)).fixed := by
    calc
      _ = p.total (T-1+1) := by rw [e]
      _ = _ := sum_range_succ _ _
  rw [Ledger.left]
  omega

theorem Regular.no_top (r : Regular p) (h : i+1 < p.width) :
    (p.step i).each = 0 := by
  have no : ¬ p.width ∣ i+1 := fun d => h.not_ge (Nat.le_of_dvd (by omega) d)
  rw [r.fee,pulse,ite_eq_right no,Nat.zero_mul]

end GMP.Queries.Epoch

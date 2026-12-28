import GMP.Queries.Epoch.Tariffs

/-!
# A boundary replaces, and never duplicates, the child's step
-/

namespace GMP.Queries.Epoch

open Stack

variable {p : Ledger} {D : Design}

def Design.own (D : Design) :=
  enterFee D.supply D.a D.d D.E.h D.rate D.factor D.unit

def Design.event (D : Design) := D.own.fixed + D.shift + 5
def Design.day (D : Design) := (issueFee D.E.h D.cuts D.count).fixed + D.boundary + 3
def Design.marks (D : Design) := D.E.limit D.a

theorem Regular.wake_layer (r : Regular p) (D : Design) (t : ℕ) :
    (D.price p t).wake = (D.price p 0).wake := by
  simp only [Design.price,costs,Design.terms,r.wake t]

theorem Regular.retire_layer (r : Regular p) (D : Design) (t : ℕ) :
    (D.price p t).retire = (D.price p 0).retire := by
  simp only [Design.price,costs,Design.terms,r.retire t]

theorem Regular.layer (r : Regular p) (h : 0 < D.width) : Regular (D.layer p) := by
  refine ⟨h,r.wake_layer D,r.retire_layer D,?_,?_⟩
  · intro i
    change (D.move p i).each = pulse D.width i * ((D.price p 0).wake.each+(D.price p 0).retire.each)
    unfold Design.move pulse
    split
    · simp only [r.wake_layer D (i+1),r.retire_layer D i,Fee.plus,replacement,Nat.one_mul]
      omega
    · simp [Fee.plus,nextFee]
  · intro i
    change pulse D.width i * ((D.price p 0).wake.fixed+(D.price p 0).retire.fixed) ≤ (D.move p i).fixed
    unfold Design.move pulse
    split
    · simp only [r.wake_layer D (i+1),r.retire_layer D i,Fee.plus,replacement,Nat.one_mul]
      omega
    · simp

theorem base_layer (D : Design) (p : Ledger) :
    (D.layer p).base = D.own.fixed+3+p.base+D.marks*p.cash := by
  simp only [Ledger.base,Ledger.cash,Design.layer,Design.price,costs,startFee,stopFee,Design.own,
    Design.terms,Fee.join,Fee.through,Fee.plus,Fee.add,Fee.eval,Design.marks]
  ring

theorem cash_layer (D : Design) (p : Ledger) :
    (D.layer p).cash = D.own.each+Bridge.closeRate D.a D.rate := by
  simp only [Ledger.cash,Design.layer,Design.price,costs,startFee,stopFee,Design.own,Design.terms,
    Fee.join,Fee.through,Fee.plus,Fee.add,Nat.add_zero,Nat.zero_add]

theorem Regular.charge (r : Regular p) (n : Nested D.branch D.width p.width) (i : ℕ) :
    ((D.layer p).step i).fixed ≤ D.day + pulse D.width i*D.event +
      (p.step i).fixed + pulse p.width i*(D.marks*p.cash) := by
  change (D.move p i).fixed ≤ _
  by_cases e : D.width ∣ i+1
  · have child := n.divides.trans e
    have cp : pulse p.width i = 1 := ite_eq_left child
    have dp : pulse D.width i = 1 := ite_eq_left e
    have prior := r.base i
    rw [cp,Nat.one_mul] at prior
    have sum : (D.price p 0).wake.fixed + (D.price p 0).retire.fixed =
        D.own.fixed+3+p.base+D.marks*p.cash := base_layer D p
    rw [Design.move,ite_eq_left e,cp,dp,Nat.one_mul,Nat.one_mul,r.retire_layer D i,r.wake_layer D (i+1)]
    simp only [Fee.plus,replacement,Design.event,Design.day]
    omega
  · have dp : pulse D.width i = 0 := ite_eq_right e
    rw [Design.move,ite_eq_right e,dp,Nat.zero_mul,Nat.add_zero]
    simp only [Design.day,nextFee,Fee.plus,Fee.eval,r.fee,Design.marks]
    rw [Nat.mul_left_comm (D.E.limit D.a) (pulse p.width i)]
    omega

end GMP.Queries.Epoch

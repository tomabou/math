import NR15.Flag.ClothBands
import NR15.Flag.DebtDilute

/-! Charges for a closed subtree of the adaptive contact calculation.
The price per certificate is local to the probes of this subtree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}
variable {X Y Z : Rule} {q : ℕ → ℕ}

theorem Bound.scaled (h : Bound X A B o n k) (b : C ≤ D*A) (t : 0 < D) :
    value X C B o n ≤ D*k := by
  induction h with
  | nil o => simp
  | single o => exact (Bound.single (X:=X) (A:=C) (B:=B) o).ge.trans b
  | @run o n q g =>
    rw [Nat.mul_add]
    exact (Bound.run (A:=C) (B:=B) g).ge.trans (Nat.add_le_add b (Nat.le_mul_of_pos_left _ t))
  | app _ _ ih₁ ih₂ => rw [Nat.mul_add]; exact (combine ..).trans (Nat.add_le_add ih₁ ih₂)

end NR15.Flag.Debt

namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x} {c : Bool}
open NR15.Flag.Ordered


def cloth (p : Level.Sound n x) (q : Slot x) (c : Bool) (k l : ℕ) :=
  Debt.use k l (fun d => piece p (cell p q d) c)

def parcel (p : Level.Sound n x) (q : Slot x) (N R k l : ℕ) :=
  N*cloth p q true k l + R*cloth p q false k l
def lengthAt (p : Level.Sound n x) (q : Slot x) (k l : ℕ) :=
  time p q (k+l) - time p q k
def quotaDebt (p : Level.Sound n x) (q : Slot x) (N R h : ℕ)
    (X : Debt.Rule) (k l : ℕ) :=
  Debt.value X (parcel p q N R k l) (N*h) (time p q k) (lengthAt p q k l)

variable {X : Debt.Rule}
theorem cloth_add (p : Level.Sound n x) (q : Slot x) (c : Bool) (k l m : ℕ) :
    cloth p q c k (l+m) = cloth p q c k l + cloth p q c (k+l) m :=
  Debt.concatenated .. 

theorem cloth_small (a : k+l ≤ pos p q + 1) :
    cloth p q c k l ≤ 9*rows p q c := by
  have v : cloth p q c 0 (pos p q+1) ≤ 9*rows p q c := by
    simpa [cloth,Debt.use] using pieces p q c
  rw [show pos p q+1 = (k+l)+(pos p q+1-(k+l)) by omega,
    cloth_add,cloth_add p q c 0 k l,zero_add] at v
  omega

theorem cloth_large (p : Level.Sound n x) (q : Slot x) (c : Bool) (k l : ℕ) :
    2*l ≤ cloth p q c k l := by
  rw [cloth,Debt.use]
  refine le_trans ?_ (sum_le_sum (s:=range l) (f:=fun _ => 2)
    (fun j _ => (Nat.le_add_left _ _ : 2 ≤ piece p (cell p q (k+j)) c)))
  rw [sum_const,card_range,smul_eq_mul,Nat.mul_comm]

theorem parcel_add (p : Level.Sound n x) (q : Slot x) (N R k l m : ℕ) :
    parcel p q N R k (l+m) = parcel p q N R k l + parcel p q N R (k+l) m := by
  unfold parcel
  rw [cloth_add,cloth_add p q false]
  ring

theorem parcel_small (a : k+l ≤ pos p q + 1) :
    parcel p q N R k l ≤ 18*load N R p q := by
  obtain ⟨u,v⟩ := rows_high p q
  have b : cloth p q true k l ≤ 18*2^shade p q := by
    have := cloth_small (c:=true) a
    omega
  have w : cloth p q false k l ≤ 18*2^lev p q := by
    have := cloth_small (c:=false) a
    omega
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left N b) (Nat.mul_le_mul_left R w)) ?_
  unfold load
  ring_nf
  omega

theorem length_add (a : k+(l+m) ≤ pos p q+1) :
    lengthAt p q k (l+m) = lengthAt p q k l + lengthAt p q (k+l) m := by
  have t := regular p q
  have u := t.mono (Nat.le_add_right k l) (show k+l ≤ pos p q+1 by omega)
  have v := t.mono (Nat.le_add_right (k+l) m) (show k+l+m ≤ pos p q+1 by omega)
  unfold lengthAt
  rw [← Nat.add_assoc]
  omega

theorem quotaDebt_add (a : k+(l+m) ≤ pos p q+1) :
    quotaDebt p q N R h X k l + quotaDebt p q N R h X (k+l) m ≤ quotaDebt p q N R h X k (l+m) := by
  unfold quotaDebt
  rw [length_add a]
  have t := Debt.apportion X (parcel_add p q N R k l m).ge (N*h) (time p q k)
    (lengthAt p q k l) (lengthAt p q (k+l) m)
  rw [show time p q k + lengthAt p q k l = time p q (k+l) from
    Nat.add_sub_of_le ((regular p q).mono (Nat.le_add_right _ _) (by omega))] at t
  exact t

theorem quotaDebt_small (a : k+l ≤ pos p q+1) :
    quotaDebt p q N R h X k l ≤ 18 * Debt.value X (load N R p q) (N*h)
        (time p q k) (lengthAt p q k l) :=
  (Debt.optimal ..).scaled (parcel_small a) (by decide)

end NR15.Flag.Aux.Ridge


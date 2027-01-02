import NR15.Current.Bound

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Current

open NR53 NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Mouth NR15.Descent NR15.Ridge
open NR15.Root.High.Logbook Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d b k t n₀ r₀ H D : ℕ}
  {i : Fin n} {j : Fin m} {e : Fin m ↪ Fin n}
  {f g u : Replace.Packet F} {p q : Scale} {X : Finset (Fin n)}
  {A : Set (Fin n)} {B : Set (Fin m)} {x y : Cabinet F}


open NR15.Balance
structure Step (n m : ℕ) (p q : Scale) (x y : Cabinet F)
    (e : Fin m ↪ Fin n) (X : Finset (Fin n)) : Prop where
  shade : ∀ i, e i ∉ X → val q i ≤ val p (e i)
  same : q.1 = p.1
  elapsed : ∀ i, Meter.value (Meter.mark q) (deck m y) i ≤
    Meter.value (Meter.mark p) (deck n x) (e i)
  used : ∀ i, Meter.value (Balance.factor q) (deck m y) i ≤
    Meter.value (Balance.factor p) (deck n x) (e i)

theorem charge (a : Meter.tall p H (deck n x)) (i : Fin n) :
    Meter.value (Balance.factor p) (deck n x) i ≤ rate p n * H := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (a i))
  simp only [Meter.value,Meter.bill,Finset.mul_sum]
  apply sum_le_sum
  intro k h
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (cap p _)

theorem pull (e : Fin m ↪ Fin n) (w : Fin n → ℕ) :
    ∑ i, w (e i) ≤ ∑ i, w i := by
  rw [← sum_image (f:=w) (s:=univ) e.injective.injOn]
  exact sum_le_sum_of_subset (subset_univ _)

def penalty (p : Scale) (n H t : ℕ) := 8 * (t * (p.1.1 * (rate p n * H)))

theorem Step.shrink (a : Step n m p q x y e X) (w : Meter.tall p H (deck n x)) :
    Meter.tall q H (deck m y) ∧
    Balance.load q (deck m y) ≤ Balance.load p (deck n x) + penalty p n H #X := by
  refine ⟨fun i => (a.elapsed i).trans (w _),?_⟩
  let L := fun i => val p i * Meter.value (Balance.factor p) (deck n x) i
  let K := fun i => if i ∈ X then p.1.1 * (rate p n * H) else 0
  have h (i : Fin m) : val q i * Meter.value (Balance.factor q) (deck m y) i ≤
      L (e i) + K (e i) := by
    refine (Nat.mul_le_mul_left _ (a.used i)).trans ?_
    unfold K L
    split
    next z =>
      have k : val q i ≤ val p (e i) + p.1.1 := by
        unfold Balance.val Mouth.value
        rw [a.same]
        split_ifs <;> omega
      exact (Nat.mul_le_mul_right _ k).trans (by
        rw [Nat.add_mul];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (charge w _)) _)
    next z => exact (Nat.mul_le_mul_right _ (a.shade i z)).trans (Nat.le_add_right _ _)
  have v := (sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans (pull e fun i => L i + K i)
  have g : ∑ i, K i = #X * (p.1.1 * (rate p n * H)) := by simp [K]
  rw [sum_add_distrib,g] at v
  unfold penalty Balance.load
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ v


end NR15.Current

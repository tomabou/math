import NR15.Root.HiWeight
import NR15.Root.HiIncrease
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


def all (p : Scale) (n : ℕ) := mass p (Set.univ : Set (Fin n))
def rate (p : Scale) (n : ℕ) := dyadic (all p n) + dyadic (all p n) + 1

structure Next (p q : Scale) (n m : ℕ) : Prop where
  bases : q.1 = p.1
  threshold : p.2.2 + 2*p.1.1 ≤ q.2.2
  space : all q m ≤ all p n

def Cross (p q : Scale) (A : Set (Fin n)) (B : Set (Fin m)) :=
  mass q B ≤ mass p A + 2*p.1.1

theorem mark (z : Next p q n m) (r : Cross p q A B) :
    Meter.mark q B ≤ Meter.mark p A := by
  have := z.threshold
  unfold Cross at r
  unfold Meter.mark
  split_ifs <;> omega

theorem factor (z : Next p q n m) (r : Cross p q A B) :
    Balance.factor q B ≤ Balance.factor p A := by
  have y := z.threshold
  unfold Cross at r
  have v : mass q B - q.2.2 ≤ mass p A - p.2.2 := by omega
  have a := dyadic_mono v
  have b := dyadic_mono z.space
  unfold all at b
  unfold Balance.factor
  split_ifs <;> omega

theorem cap (p : Scale) (A : Set (Fin n)) :
    Balance.factor p A ≤ rate p n * Meter.mark p A := by
  have t : mass p A - p.2.2 ≤ all p n :=
    (Nat.sub_le _ _).trans (Mouth.monotone (Set.subset_univ _))
  have b := dyadic_mono t
  unfold Balance.factor Meter.mark rate
  unfold all at *
  split <;> simp [b]


end NR15.Current

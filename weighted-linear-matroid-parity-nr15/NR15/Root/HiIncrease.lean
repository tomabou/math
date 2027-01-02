import NR15.Root.HighAdvance
import NR15.Tariff.Cost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Glide
open NR53 NR53.Branched NR15.Balance NR15.Mouth NR15.Descent NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n N R h H j : ℕ}
  {x y z : Depot F} {p q : Scale} {L : Prices R h} {S : Selection R} {ord : Prop}
  {C : Set (Fin n)} {B D : Deck F n} {f g : Set (Fin n) → ℕ}


def Higher (p q : Scale) := q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ p.2.2 ≤ q.2.2

theorem Higher.equal (a : Higher p q) (C : Set (Fin n)) : mass q C = mass p C := by
  unfold mass Mouth.value
  simp only [a.1,a.2.1]

theorem Higher.amend (a : Higher p q) (f : Fin n → ℕ) :
    total q f = total p f := by
  unfold total Balance.val Mouth.value
  simp only [a.1,a.2.1]

theorem Higher.height (a : Higher p q) (C : Set (Fin n)) : Meter.mark q C ≤ Meter.mark p C := by
  rw [Meter.mark,Meter.mark,a.equal]
  have := a.2.2
  split_ifs <;> omega

theorem Higher.tariff (a : Higher p q) (C : Set (Fin n)) : factor q C ≤ factor p C := by
  rw [factor,factor,a.equal,a.equal]
  have e := a.2.2
  have := dyadic_mono (Nat.sub_le_sub_left a.2.2 (mass p C))
  split_ifs <;> omega

theorem smaller (v : ∀ C, f C ≤ g C) (a : Deck F n) (i : Fin n) :
    Meter.value f a i ≤ Meter.value g a i :=
  sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (v _))

theorem Higher.cheaper (a : Higher p q) (x : Deck F n) : Balance.load q x ≤ Balance.load p x := by
  unfold Balance.load Balance.potential
  rw [a.amend]
  exact Nat.mul_le_mul_left _ (total_le _ (smaller a.tariff x))

def penalty (m : ℕ) := 16 * (dyadic m + dyadic m + 1) * m

theorem penalty_mono {m b : ℕ} (h : m ≤ b) : penalty m ≤ penalty b :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add (dyadic_mono h) (dyadic_mono h)))) h

theorem extra_tall (a : Glow.Effect x y n L S p ord)
    (v : Meter.tall p H (deck n (start x 0))) :
    Meter.tall p (H+2) (deck n (start y 0)) := by
  have u (C : Set (Fin n)) (b : ord ∨ mass p C ≤ p.2.2) :
      Meter.mark p C ≤ if ord then 1 else 0 := by
    rw [Meter.mark]
    split_ifs <;> grind
  intro i
  refine (a.stay _ _ u (fun h => ite_eq_right h) i).trans ?_
  exact Nat.add_le_add (v i) (by split <;> decide)

theorem extra_time (a : Glow.Effect x y n L S p ord)
    (b : mass p (Set.univ : Set (Fin n)) ≤ H) :
    Balance.load p (deck n (start y 0)) ≤ Balance.load p (deck n (start x 0)) + penalty H := by
  let D := dyadic H + dyadic H + 1
  have u (C : Set (Fin n)) (t : ord ∨ mass p C ≤ p.2.2) :
      factor p C ≤ if ord then D else 0 := by
    have k := dyadic_mono ((Nat.sub_le (mass p C) p.2.2).trans ((Mouth.monotone (Set.subset_univ C)).trans b))
    have l := dyadic_mono b
    unfold factor D
    split_ifs <;> grind
  have s : total p (Meter.value (factor p) (deck n (start y 0))) ≤
      total p (fun i => Meter.value (factor p) (deck n (start x 0)) i +
        2*D * flag (Set.univ : Set (Fin n)) i) := by
    apply total_le
    intro i
    refine (a.stay _ _ u (fun h => ite_eq_right h) i).trans ?_
    rw [flag,ite_eq_left (Set.mem_univ _),mul_one]
    split <;> omega
  rw [total_plus,total_mul,total_flag] at s
  unfold Balance.load Balance.potential penalty
  apply (Nat.mul_le_mul_left 8 s).trans
  rw [Nat.left_distrib,← Nat.mul_assoc 8 (2*D),← Nat.mul_assoc 8 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _

end Glide
end NR15.Root.High

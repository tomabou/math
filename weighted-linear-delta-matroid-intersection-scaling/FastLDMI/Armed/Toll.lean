import FastLDMI.Armed.Debt

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}

variable [DecidableEq K]
  {i' j' : V} {w z : ℤ} {t : ℕ}
open Tier.Track

def ink (C : Finset V) (f : V → K) := C.filter fun i => f i ≠ 0
def tax (t : ℕ) (C : Finset V) (f : V → K) : ℤ := ↑(min t (ink C f).card)
def load (C : Finset V) (q : V → ℤ) (w z : ℤ) := ∑ i ∈ C, meter w z (q i)

theorem tax_lim (C : Finset V) (f : V → K) (t : ℕ) :
    0 ≤ tax t C f ∧ tax t C f ≤ t ∧ tax t C f ≤ C.card := by
  have := card_le_card (show ink C f ⊆ C from filter_subset ..)
  unfold tax; omega

theorem load_le (C : Finset V) (q : V → ℤ) (w z : ℤ) :
    0 ≤ load C q w z ∧ load C q w z ≤ 4*C.card := by
  refine ⟨sum_nonneg fun i _ => (meter_range ..).1,?_⟩
  have a := sum_le_sum (s:=C) fun i _ => (meter_range w z (q i)).2
  simpa [load,mul_comm] using a

theorem load_trim (a : J ⊆ C) (q : V → ℤ) (w z : ℤ) :
    load C q w z ≤ load J q w z + 4*(C.card - (J.card:ℤ)) := by
  have d := (load_le (C \ J) q w z).2
  rw [card_sdiff_of_subset a,Nat.cast_sub (card_le_card a)] at d
  unfold load at *
  rw [← sum_sdiff a,add_comm]
  exact add_le_add le_rfl d

theorem meter_sum {g : V → ℤ} {x y : ℤ} (z₀ : h ∈ C)
    (p : ∀ i ∈ C, i ≠ h → meter w z (q i) + g i ≤ meter x y (b.q i))
    (s : g h ≤ 1) :
    load C q w z + (∑ i ∈ C, g i) ≤ load C b.q x y + 5 := by
  have r : (∑ i ∈ C, if i = h then (5:ℤ) else 0) = 5 := by simp [z₀]
  unfold load
  conv => rhs; rhs; rw [← r]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i t
  split
  · subst i; have := meter_range w z (q h); have := meter_range x y (b.q h); omega
  simpa using p i t (by assumption)

theorem load_step (y : Branch P (Isle.inside C) h q L l f b M)
    (a : i ∈ C) (k : j ∈ C) (n : i ≠ j)
    (d : Follows h b.q i i') (d' : Follows h b.q j j')
    (u : w ≤ q i) (v : z ≤ q j)
    (r : Tier.ShortRow (Isle.inside C) h l f b.q) (t : ℕ) :
    load C q w z + tax t C f ≤
      load C b.q (min (w+l) (b.q i')) (min (z+l) (b.q j')) + 5 +
      t*(burn l w (q i) (b.q i') + burn l z (q j) (b.q j')) := by
  let R := burn l w (q i) (b.q i') + burn l z (q j) (b.q j')
  obtain ⟨n₀,m⟩ := burn_ok y a k n d d' u v
  let x := min (w+l) (b.q i')
  let s := min (z+l) (b.q j')
  have step (b₀ : V) (p : b₀ ∈ C) (g : b₀ ≠ h) :
      meter w z (q b₀) ≤ meter x s (b.q b₀) := by
    rw [y.prices _ p,if_neg g]
    have l₁ : side w (b.q b₀-l) ≤ side x (b.q b₀) := side_mono (by unfold x; omega)
    have l₂ : side z (b.q b₀-l) ≤ side s (b.q b₀) := side_mono (by unfold s; omega)
    unfold meter; omega
  by_cases c : R = 0
  · have e : load C q w z + (∑ i ∈ C, if f i ≠ 0 then (1:ℤ) else 0) ≤
        load C b.q x s + 5 := by
      refine meter_sum y.center ?_ (by split <;> decide)
      intro i₀ p g
      split
      · rename_i j₀
        have l₁ := y.ready.2 i₀ p j₀
        have l₂ := r i₀ p j₀
        have e := y.prices i₀ p
        rw [if_neg g] at e
        unfold meter x s
        rcases m c with a|a
        · rw [a.2.2]
          have := side_gain l _ e a.2.1 l₁ l₂ y.positive
          have b₂ : side z (q i₀) ≤ side s (b.q i₀) := side_mono (by unfold s; omega)
          unfold s at b₂; omega
        · rw [a.2.2]
          have := side_gain l _ e a.2.1 l₁ l₂ y.positive
          have b₂ : side w (q i₀) ≤ side x (b.q i₀) := side_mono (by unfold x; omega)
          unfold x at b₂; omega
      simpa using step i₀ p g
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
    change load C q w z + ((ink C f).card:ℤ) ≤ _ at e
    change _ ≤ load C b.q x s + 5 + t*R
    rw [c,mul_zero,add_zero]
    exact (add_le_add_right (Int.ofNat_le.mpr (min_le_right ..)) _).trans e
  have e := meter_sum (g:=fun _ => 0) y.center (fun i a b => by simpa using step i a b)
    (by simp)
  simp only [sum_const_zero,add_zero] at e
  have h₀ : 1 ≤ R := by unfold R at *; omega
  have k₀ := mul_le_mul_of_nonneg_left h₀ (Int.natCast_nonneg t)
  change _ ≤ load C b.q x s + 5 + t*R
  have := (tax_lim C f t).2.1
  omega


end
end FastLDMI.Armed

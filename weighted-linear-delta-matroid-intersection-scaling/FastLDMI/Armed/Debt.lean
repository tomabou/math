import FastLDMI.Armed.Down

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

variable {i' j' : V} {w z : ℤ}

def burn (l d p a : ℤ) := a + min (d+l) a - p - d
def current (q : V → ℤ) (i j : V) (d e : ℤ) (x : ℤ) :=
  2*x - q i - q j - d - e

theorem burn_eq (t : ℤ) (q p : V → ℤ) (i j i' j' : V) (d e l : ℤ) :
    current q i j d e t =
      current p i' j' (min (d+l) (p i')) (min (e+l) (p j')) t +
        (burn l d (q i) (p i') + burn l e (q j) (p j')) := by
  unfold current burn; ring

theorem burn_ok (y : Branch P (Isle.inside C) h q L l f b M)
    (a : i ∈ C) (k : j ∈ C) (n : i ≠ j)
    (t : Follows h b.q i i') (d : Follows h b.q j j')
    (u : w ≤ q i) (v : z ≤ q j) :
    let r := burn l w (q i) (b.q i') + burn l z (q j) (b.q j')
    0 ≤ r ∧ (r = 0 →
      (i = h ∧ w = b.q h + l ∧ min (w+l) (b.q i') = b.q h) ∨
      (j = h ∧ z = b.q h + l ∧ min (z+l) (b.q j') = b.q h)) := by
  have l₀ := y.positive
  have r := y.prices _ a
  have s := y.prices _ k
  unfold Follows at t d
  dsimp only [burn]
  by_cases p : i = h
  · subst i
    rw [if_pos rfl] at r t
    rw [if_neg (Ne.symm n)] at s d
    subst j'
    exact ⟨by omega,fun a => .inl ⟨rfl,by omega,by omega⟩⟩
  rw [if_neg p] at t r
  subst i'
  by_cases g : j = h
  · subst j
    rw [if_pos rfl] at d s
    exact ⟨by omega,fun a => .inr ⟨rfl,by omega,by omega⟩⟩
  rw [if_neg g] at d s
  subst j'
  exact ⟨by omega,by omega⟩

open Tier.Track

def meter (w z x : ℤ) : ℤ := (side w x : ℤ) + side z x

theorem meter_range (w z x : ℤ) : 0 ≤ meter w z x ∧ meter w z x ≤ 4 := by
  have := side_le w x
  have := side_le z x
  unfold meter; omega

theorem side_mono {x y p q : ℤ} (z : x-p ≤ y-q) : side y q ≤ side x p := by
  unfold side; split_ifs <;> omega

theorem side_gain {x y p : ℤ} (l d : ℤ) (a : p = d-l)
    (b : x = y+l) (c : y ≤ d) (g : d ≤ y+2*l) (u : 0 < l) :
    side x p + 1 ≤ side y d := by
  unfold side; split_ifs <;> omega


end
end FastLDMI.Armed

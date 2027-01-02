import NR53.TieLabTrail

/-! A charged observation after a zero-gain run never requires another solve. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n N : ℕ}

/-! A pre-observation strictly decreases the number of wrong bits in the entire mask. -/
def load (a : Settings) (s : State F) :=
  (live a s).card * (2*a.1.2+1) + distance (selected a s) (marked a)

def limit (a : Settings) := (a.1.1+1)*(2*a.1.2+1)

theorem distance_bound (J Z : Selection p) : distance J Z ≤ 2*p := by
  have g : (J \ Z).card ≤ p := by simpa using card_le_univ (J \ Z)
  have e : (Z \ J).card ≤ p := by simpa using card_le_univ (Z \ J)
  unfold distance
  omega

theorem load_limit (a : Settings) (s : State F) : load a s ≤ limit a := by
  have e : (live a s).card ≤ a.1.1 := by simpa using card_le_univ (live a s)
  have m := Nat.mul_le_mul_right (2*a.1.2+1) e
  have z := distance_bound (selected a s) (marked a)
  rw [load,limit,Nat.succ_mul a.1.1]
  omega

theorem align_drop (J Z E : Selection p) :
    distance J (align J Z E) + mismatch J Z E = distance J Z := by
  have x : J \ align J Z E = (J \ Z) \ E := by ext; simp [align]; tauto
  have y : align J Z E \ J = (Z \ J) \ E := by ext; simp [align]; tauto
  have h : (J ∩ E) \ (Z ∩ E) = (J \ Z) ∩ E := by ext; simp; tauto
  have t : (Z ∩ E) \ (J ∩ E) = (Z \ J) ∩ E := by ext; simp; tauto
  simp only [mismatch,distance,x,y,h,t]
  have := card_sdiff_add_card_inter (J \ Z) E
  have := card_sdiff_add_card_inter (Z \ J) E
  omega

theorem fresh_drop (b : observeNow a s = true) (h : 0 < a.2.1.1) :
    distance (selected a s) (chosen a.1.2 (fresh a s)) < distance (selected a s) (marked a) := by
  rw [fresh,ite_eq_left b,paint_correct]
  have u := align_drop (selected a s) (marked a) (visible a)
  simp only [observeNow,Bool.and_eq_true,decide_eq_true_eq] at b
  have m : 0 < mismatch (selected a s) (marked a) (visible a) :=
    lt_of_lt_of_le (pow_pos h 8) b.2
  omega

/-! Update only after a charged observation, keeping the selected IDs, live mask and numerical dual. -/
section

abbrev Packet (F : Type) := (Mem Bool × Mem Bool) × State F

def focus (a : Settings) (x : Packet F) : Settings := (a.1,a.2.1,x.1)

abbrev Repricer (F : Type) := Data F → Mem Bool × State F

structure Repriced (Q : Scope F) (ρ : Repricer F) : Prop where
  adjust : ∀ {a : Settings} {s : State F} {N h} {A : Mat F a.1.1 a.1.2}
      {c} {L : Prices a.1.1 h},
    InView Q a s N A (markedCost c (marked a)) L → observeNow a s = true →
    (ρ (a,s)).2.1 = s.1 ∧
    InView Q (a.1,a.2.1,fresh a s,(ρ (a,s)).1) (ρ (a,s)).2 N A
      (markedCost c (chosen a.1.2 (fresh a s))) L

variable {Q : Scope F} {ρ : Repricer F}

structure Changed (Q : Scope F) (a : Settings) (s : State F) (N : ℕ)
    (A : Mat F a.1.1 a.1.2) (c : Fin a.1.2 → ℤ) (L : Prices a.1.1 h)
    (x : Packet F) : Prop where
  same : x.2.1 = s.1
  marks : x.1.1 = fresh a s
  view : InView Q (focus a x) x.2 N A (markedCost c (marked (focus a x))) L

end

/-! Use a numerical fuel bound and accumulate only entered iterations. -/
section

def allowed (Q : Scope F) (x : Data F) : Prop :=
  ∃ (N e : ℕ) (E : Mat F x.1.1.1 x.1.1.2) (c : Fin x.1.1.2 → ℤ) (P : Prices x.1.1.1 e),
    InView Q x.1 x.2 N E (markedCost c (marked x.1)) P

variable {Q : Scope F} {ρ : Repricer F}

end

/-! The reading charge and the repricing charge are incurred only in their respective branches. -/
section

def needed (Q : Scope F) (x : Data F) := allowed Q x ∧ observeNow x.1 x.2 = true

variable {Q : Scope F} {ρ : Repricer F} {W : Data F → ℝ} {x : Data F}

end

end NR53.Branched.Rescan.Renew

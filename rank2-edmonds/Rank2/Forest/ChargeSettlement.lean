import Rank2.Forest.ChargeBoundary

/-! The cost of a settlement is proportional to its drop in
potential, plus one extra block only for a dense restart. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


variable {K : Type} [Field K] {s : Lane m p} {Q : Scene m p}
    {o : Visit s.Y} {e : Departure s} {g : Gauge K} {x y : Fin m → K}
    {C : Mid m K} {R : EntryTable m p K} {a q : Probe p K}

def window (j : Design m n p) (s : Lane m p) (Q : Scene m p) :=
  drop s.Y Q.Y*j.rate+Q.atReset (j.block*j.rate)

theorem live {x : ℕ} (hx : x ≤ fee f m c (drop s.Y Q.Y*j.rate)) :
    x ≤ fee f m c (window j s Q) := reduce hx (Nat.le_add_right ..)

theorem reset {x : ℕ} (hx : x ≤ fee f m c (j.block*j.rate)) :
    Q.atReset x ≤ fee f m c (window j s Q) := by
  cases Q with
  | run => exact Nat.zero_le _
  | reset => exact reduce hx (Nat.le_add_left ..)

theorem materialize (f : Rates) (hh : Budget j e Q) :
    Q.atReset (f.fullW j e.size) ≤
      fee f m (24240*f.c) (window j s Q) := by
  have hw := hh.size
  cases Q with
  | run => exact Nat.zero_le _
  | reset U =>
    simp only [window,Scene.atReset]
    refine amplify (lower f m (full f j e.size)) ?_
    rw [← add_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

theorem strip_check (f : Rates) (j : Design m n p) (t : ℕ) :
    4*t*(p*23) ≤ fee f m 400 (t*j.rate) := by
  have hp := j.right.trans (Nat.mul_le_mul_left _ (base j))
  refine lower f m ?_
  calc
    _ ≤ 4*t*((4*j.rate)*23) := by gcongr
    _ ≤ _ := by ring_nf;omega

def hearingCoeff (f : Rates) := 8*challengeCoeff f + (8+8)*f.c + 400 + challengeCoeff f

theorem screen (f : Rates) (hh : Budget j e Q) :
    Dues.screen f j e Q ≤ fee f m (hearingCoeff f) (window j s Q) := by
  have hn : j.block ≤ 4*j.block := Nat.le_mul_of_pos_left _ (by decide)
  have h₁ := challenge f m j.pos hn (screen_charge f j)
  have h₂ := challenge f m (width_pos m) j.right (screen_big f j)
  exact plus (live (plus (plus (expand (reduce h₁ j.terms.scan) hh.gap)
    (narrow_read f hh (le_refl (8*drop s.Y Q.Y)))) (strip_check f j _)))
    (reset (reduce h₂ j.terms.dense))

def paymentCoeff (f : Rates) := renewCoeff f+24240*f.c

theorem payment (he : f.η ≤ 1) (hh : Budget j e Q) :
    Dues.charges f j e Q ≤ fee f m (paymentCoeff f) (window j s Q) :=
  plus (live (renew he hh)) (materialize f hh)

theorem gates (f : Rates) (hh : Budget j e Q) :
    3*Meter.price m ≤ fee f m 9000 (window j s Q) := by
  have hd : 0 < drop s.Y Q.Y := by have := hh.gap; have := j.terms.pos; omega
  refine live (elevate ?_)
  have hb := (base j).trans (Nat.le_mul_of_pos_left _ hd)
  have hl := levels_le f m
  calc
    _ = 9000*levels m*width m := by unfold Meter.price; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) hb

def settlementCoeff (f : Rates) := 9000 + (extendCoeff f +
    (wakeCoeff f + (extendCoeff f + (hearingCoeff f+paymentCoeff f))) + resetCoeff f)

theorem paid (he : f.η ≤ 1) (T : Assets f d m p) (hh : Budget j e Q) :
    Dues.whole T j e Q ≤ fee f m (settlementCoeff f) (window j s Q) :=
  plus (gates f hh) (plus (plus (live (extend he hh)) (plus (live (wake T hh))
    (plus (live (second he hh)) (plus (screen f hh) (payment he hh)))))
    (reset (replace T j)))

theorem settled (he : f.η ≤ 1) (T : Assets f d m p)
    (hs : s.Fits j.block) (ho : Outcome.Positive j g c x C R a q o e y)
    (hp : Scene.Paid j e Q) :
    Outcome.continued f j o e + Dues.whole T j e Q ≤
      fee f m (moveCoeff f+settlementCoeff f) (window j s Q) :=
  plus (live (moved he hs ho hp)) (paid he T (budget ho hp))

end Rank2.Forest.Epoch.Finance


import Rank2.Forest.ChargeShift

/-! The active part of a pass is linear in its contraction,
except at the last numerical improvement, when its scale is
still bounded by the ambient number of variables. -/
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

theorem expand {x y : ℕ} (hx : x ≤ fee f m c (i*j.rate)) (hi : i ≤ k*y) :
    x ≤ fee f m (k*c) (y*j.rate) :=
  amplify hx ((Nat.mul_le_mul_right _ hi).trans_eq (mul_assoc ..))

theorem fits {x y : ℕ} (hx : x ≤ fee f m c (i*j.rate)) (hi : i ≤ y) :
    x ≤ fee f m c (y*j.rate) := reduce hx (Nat.mul_le_mul_right _ hi)

theorem journal (f : Rates) (j : Design m n p) :
    Retry.Deck.expense m ≤ fee f m 3000000 (j.gap*j.rate) := by
  apply elevate
  rw [Retry.Deck.expense,mul_right_comm]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (levels_le f m))
    ((width_le m).trans (base_gap j))

def responseCoeff (f : Rates) :=
  answerCoeff*access f+buildCoeff f+batchCoeff f+3000000

theorem response (f : Rates) (ho : o.Valid j.single j.limit C R a q) (e : Departure s) :
    e.expense f j o ≤ fee f m (responseCoeff f)
      ((j.gap+(o.demand+o.volume)+e.flight.scale)*j.rate) := by
  unfold Departure.expense Visit.fare
  rw [← add_assoc,← add_assoc]
  exact plus (plus (plus (fits (ballots f j) (by omega))
    (fits (elevate (chosen_le f ho)) (by omega)))
    (fits (batch f j e.flight.scale) (by omega))) (fits (journal f j) (by omega))

def priorCoeff (f : Rates) := scanCoeff f+inquiryCoeff f

def closeCoeff (f : Rates) := priorCoeff f + f.c

theorem closed (f : Rates) (j : Design m n p) (hs : s.Fits j.block) (o : Visit s.Y) :
    Outcome.ordered f j o + f.fullW j 0 ≤
      fee f m (closeCoeff f) (Tariffs.start m+j.block*j.rate) := by
  have hl := Nat.mul_le_mul_right j.rate (letter j)
  exact plus (plus (reduce (elevate (scan f j hs)) (hl.trans (Nat.le_add_left ..)))
    (reduce (elevate (investigate f j o)) (Nat.le_add_right ..)))
    (reduce (full_zero f j) (Nat.le_add_left ..))

theorem early (f : Rates) (j : Design m n p) (hs : s.Fits j.block) :
    Outcome.first f j s ≤ fee f m (scanCoeff f+gainCoeff f) (Tariffs.start m+width m*j.rate) :=
  reduce (elevate (first f j hs)) ((Nat.mul_le_mul_right _ ((letter j).trans (outer j))).trans
    (Nat.le_add_left ..))

def winCoeff (f : Rates) := priorCoeff f + (80000*responseCoeff f+2*shiftCoeff f)

theorem won (he : f.η ≤ 1) (hs : s.Fits j.block)
    (ho : Outcome.Positive j g c x C R a q o e y) :
    Outcome.continued f j o e ≤ fee f m (winCoeff f) (Tariffs.start m+width m*j.rate) := by
  have hm := width_le m
  have hg := (letter j).trans (outer j)
  have hc := ho.departure.valid.bounded
  have hd := o.demand_le
  have hv := o.valid_volume
  have hz := e.size_le
  refine plus (plus ?_ ?_) (plus ?_ ?_)
  · exact reduce (fits (elevate (scan f j hs)) hg) (Nat.le_add_left ..)
  · exact reduce (elevate (investigate f j o)) (Nat.le_add_right ..)
  · exact reduce (expand (response f ho.visit e)
      (by omega : j.gap+(o.demand+o.volume)+e.flight.scale ≤ 80000*width m)) (Nat.le_add_left ..)
  · exact reduce (expand (shift f j he (hs.held.trans hs.room) hz)
      (by omega : j.gap+e.size ≤ 2*width m)) (Nat.le_add_left ..)

structure Budget (j : Design m n p) (e : Departure s) (Q : Scene m p) : Prop where
  records : e.flight.ledger.size ≤ drop s.Y Q.Y
  gap : j.gap ≤ 8*drop s.Y Q.Y
  size : e.size ≤ 24240*drop s.Y Q.Y
  usage : e.usage Q.Y ≤ 200000*drop s.Y Q.Y

theorem budget (ho : Outcome.Positive j g c x C R a q o e y)
    (hp : Scene.Paid j e Q) : Budget j e Q := by
  have hc := ho.departure.valid.paid
  have hf := ho.departure.valid.few
  have hs : e.size ≤ e.flight.scale := ho.departure.valid.narrow
  have hl := hp.progress
  have hg : j.gap ≤ 8*e.flight.ledger.size := by
    have hd := ho.departure.charged
    have ha := ho.advance
    unfold Visit.Advance at ha
    split at ha
    · next hh => have := j.terms.one hh;omega
    · omega
  refine ⟨hl,by omega,by omega,?_⟩
  unfold Departure.usage
  omega

def moveCoeff (f : Rates) :=
  8*scanCoeff f+9*inquiryCoeff f+(25000*responseCoeff f+25000*shiftCoeff f)

theorem moved (he : f.η ≤ 1) (hs : s.Fits j.block)
    (ho : Outcome.Positive j g c x C R a q o e y) (hp : Scene.Paid j e Q) :
    Outcome.continued f j o e ≤ fee f m (moveCoeff f) (drop s.Y Q.Y*j.rate) := by
  have hh := budget ho hp
  have hg := hh.gap
  have hu := hh.size
  have hc := ho.departure.valid.paid.trans (Nat.mul_le_mul_left _ hp.progress)
  have ht := ho.departure.charged.trans hp.progress
  exact plus (plus (expand (elevate (scan f j hs)) hg)
    (expand (elevate (advancing f ho.visit ho.advance))
      (by omega : j.gap+o.volume ≤ 9*drop s.Y Q.Y)))
    (plus (expand (response f ho.visit e)
      (by omega : j.gap+(o.demand+o.volume)+e.flight.scale ≤ 25000*drop s.Y Q.Y))
      (expand (shift f j he (hs.held.trans hs.room) e.size_le)
      (by omega : j.gap+e.size ≤ 25000*drop s.Y Q.Y)))

end Rank2.Forest.Epoch.Finance


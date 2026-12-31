import Rank2.Forest.ChargePass

/-! Pivot-basis extension and refresh of both terminal caches.
The size of an incoming panel is bounded by the drop in potential.
This also supplies a dimension bound, including on the last
movement of an interval. -/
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

theorem log_pos (m : ℕ) : 0 < Tariffs.logFactor m := Nat.succ_pos _

theorem log_m (m : ℕ) : Nat.log 2 m ≤ Tariffs.logFactor m :=
  (Nat.log_mono_right (width_le m)).trans
    ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ 1))

theorem potential (Y : Memory m p) :
    Y.potential ≤ 6*Tariffs.logFactor m*width m := by
  have hl := log_m m
  have hu := log_pos m
  have hm := width_le m
  refine Y.potential_le.trans ?_
  calc
    _ ≤ 5*width m*Tariffs.logFactor m + width m*Tariffs.logFactor m :=
      Nat.add_le_add ((Nat.mul_le_mul_left _ hm).trans (Nat.le_mul_of_pos_right _ hu))
        (Nat.mul_le_mul hm hl)
    _ = _ := by ring

theorem spent (f : Rates) (Y Z : Memory m p) :
    drop Y Z ≤ 6*loss f m*width m :=
  (Nat.sub_le ..).trans ((potential Y).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (log_loss ..))))

theorem panel_room (f : Rates) {Y Z : Memory m p} (hv : v ≤ 200000*drop Y Z) :
    width v ≤ 1200001*loss f m*width m := by
  have ha := hv.trans (Nat.mul_le_mul_left _ (spent f Y Z))
  have hh : 0 < loss f m*width m := Nat.mul_pos (loss_pos ..) (width_pos ..)
  unfold width at *
  ring_nf at ha hh ⊢
  omega

def feedCoeff (f : Rates) := 123*(200008*77+200008*thinCoeff (f.pivot*20) 1200001)

theorem feed (he : f.η ≤ 1) (hh : Budget j e Q)
    (hv : v ≤ 200000*drop s.Y Q.Y) :
    f.feedW j v ≤ fee f m (feedCoeff f) (drop s.Y Q.Y*j.rate) := by
  have hg := hh.gap
  have hp := j.terms.pos
  have ha : j.gap+v ≤ 200008*drop s.Y Q.Y := by omega
  have hw : width v ≤ 200008*drop s.Y Q.Y := by unfold width;omega
  have ht := thin j (f.pivot*20) he (by decide : 0 < 1200001) (panel_room f hv)
  unfold Rates.feedW Feeder.work Feeder.raw Feeder.solveW
  rw [mul_assoc 77,← mul_assoc f.pivot]
  refine scale (plus ?_ (expand ht hw)) 123
  exact expand (lower f m (Nat.mul_le_mul_left 77 (fetch_raw j v))) ha

def freshCoeff (f : Rates) := 2*((142+f.c)*1000016)

theorem fresh (f : Rates) (hh : Budget j e Q)
    (hv : i+v ≤ 1000000*drop s.Y Q.Y) :
    f.upW j i v ≤ fee f m (freshCoeff f) (drop s.Y Q.Y*j.rate) := by
  have hg := hh.gap
  have hs := Nat.add_le_add (fetch_raw j i) (fetch_raw j v)
  rw [← add_mul,← add_mul] at hs
  have hc : (j.gap+i)+(j.gap+v) ≤ 1000016*drop s.Y Q.Y := by omega
  unfold Rates.upW Cup.pay Cache.refreshW
  rw [mul_assoc]
  apply scale
  apply lower
  calc
    _ ≤ (142+f.c)*(1000016*drop s.Y Q.Y*j.rate) :=
      Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_right _ hc))
    _ = _ := by ring

def extendCoeff (f : Rates) := feedCoeff f+freshCoeff f

theorem extend (he : f.η ≤ 1) (hh : Budget j e Q) :
    Link.firstW f j e ≤ fee f m (extendCoeff f) (drop s.Y Q.Y*j.rate) := by
  have hs := hh.size
  exact plus (feed he hh (by omega : 2*e.size ≤ 200000*drop s.Y Q.Y))
    (fresh f hh (by omega : e.size+2*e.size ≤ 1000000*drop s.Y Q.Y))

theorem second (he : f.η ≤ 1) (hh : Budget j e Q) :
    f.feedW j (e.usage Q.Y) + f.upW j 0 (e.usage Q.Y) ≤
    fee f m (extendCoeff f) (drop s.Y Q.Y*j.rate) := by
  have hs := hh.usage
  exact plus (feed he hh hs)
    (fresh f hh (by omega : 0+e.usage Q.Y ≤ 1000000*drop s.Y Q.Y))

end Rank2.Forest.Epoch.Finance


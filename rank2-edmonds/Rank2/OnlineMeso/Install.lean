import Rank2.OnlineMeso.Bands
import Rank2.OnlineMeso.Short

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineMeso
open Online Internal Meso Polynomial PivotLocal OnlinePivot
variable {m d k L c a b : ℕ} {A B : Wire}
variable {n p i j l w u t v h z N C R b' D₀ Q G W T : ℕ} {K : Type}
  {q r : Stage d n p m} {P H : ℕ[X]} {ε α β γ δ D X Y : ℝ}
variable {U : UniformMM.Config} {F : Phase d n p m}
open Reset


/-! These records close the implementations over the three fixed
bands. The source indices, real exponents and bound proofs are erased. -/
structure SmallKit where
  l : ℕ
  c : ℕ
  f : Guard Short
  run : ShortEC f.spec l c

structure HighKit where
  l : ℕ
  c : ℕ
  f : Guard Band
  run : BandEC f.spec l c (17/25) (18/25)

structure MediumKit where
  l : ℕ
  c : ℕ
  f : Guard Band
  run : BandEC f.spec l c (49/100) (17/25)

structure Pivot where
  Q : ℕ
  C : ℕ
  G : ℕ
  u : UniformMM.Config
  bank : Bank Q C G 1 u

namespace Pivot
variable (s : Pivot)

noncomputable def initial (f : SmallKit) : Plan :=
  restrict (Short.source s.bank f.f.spec (fun _ => 2)) f.l

noncomputable def last (f : SmallKit) : Plan :=
  restrict (Short.source s.bank f.f.spec (Stage.slack (49/100) 1)) f.l

noncomputable def high (f : HighKit) (A : ℕ) : Plan :=
  restrict (Band.source s.bank f.f.spec (17/25) (18/25) (A+2)) f.l

noncomputable def medium (f : MediumKit) : Plan :=
  restrict (Band.source s.bank f.f.spec (49/100) (17/25) (1+2)) f.l

def initialRun (f : SmallKit) : Runs (s.initial f) (price f.c+32) 39 := by
  have h := Short.online s.bank f.f (Guard.wrap (fun _ : ℕ => (2 : ℕ))) f.run
    (by rw [Guard.spec_wrap];exact two)
  rw [Guard.spec_wrap] at h
  exact restrictEC h

def lastRun (f : SmallKit) : Runs (s.last f) (price f.c+32) 39 := by
  have h := Short.online s.bank f.f (Guard.wrap (Stage.slack (49/100) 1)) f.run
    (by rw [Guard.spec_wrap];exact finishSteps)
  rw [Guard.spec_wrap] at h
  exact restrictEC h

def highRun (f : HighKit) (A : ℕ) : Runs (s.high f A) (price f.c+38) 39 := by
  have h := Band.online s.bank f.f (Guard.wrap (17/25)) (Guard.wrap (18/25)) (c:=f.c)
    (l:=f.l) (by simp only [Guard.spec_wrap];exact f.run)
    (by simp only [Guard.spec_wrap];exact highPair)
    (by simp only [Guard.spec_wrap];norm_num) (A+2) (by omega)
  simp only [Guard.spec_wrap] at h
  exact restrictEC h

def mediumRun (f : MediumKit) : Runs (s.medium f) (price f.c+38) 39 := by
  have h := Band.online s.bank f.f (Guard.wrap (49/100)) (Guard.wrap (17/25)) (c:=f.c)
    (l:=f.l) (by simp only [Guard.spec_wrap];exact f.run)
    (by simp only [Guard.spec_wrap];exact mediumPair)
    (by simp only [Guard.spec_wrap];norm_num) (1+2) (by decide)
  simp only [Guard.spec_wrap] at h
  exact restrictEC h

def warmRun (f : SmallKit) : Executes (priced (s.initial f)) (price f.c+32) 39 := by
  have h := pricedRun (Guard.wrap (s.initial f)) (c:=price f.c+32) (a:=39)
    (by rw [Guard.spec_wrap];exact s.initialRun f)
  rw [Guard.spec_wrap] at h
  exact h

noncomputable def system (h : HighKit) (m : MediumKit) (f : SmallKit) (A : ℕ) : Plan :=
  thenDo (thenDo (s.high h A) (s.medium m)) (s.last f)

def middleRun (h : HighKit) (m : MediumKit) (f : SmallKit) (A : ℕ) :
    BoundedExec (s.system h m f A)
      (2*max (max (price h.c+38) (price m.c+38)) (price f.c+32)) 181 :=
  bounded (thenRun (thenRun (s.highRun h A) (s.mediumRun m)) (s.lastRun f))

end Pivot

end Rank2.OnlineMeso

import Rank2.Forest.Services
import Rank2.Meso.Entry

/-! Heights are set from the original call. The bounded source rows
are recomputed from the raw tables and the current probes alone,
independently of previously normalized pivot heights. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso.Delay Code Run Circuit

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x : Fin m → K}
    {f : Rates} {j : Design m n p} {s : Lane m p} {l : Spool s n K}

namespace Rates
variable (f : Rates) (j : Design m n p) (h : ℕ)

def tableH := Rebuild.prepareH p h + f.readH j h

def front := f.tableH j h + f.readH j (f.tableH j h) +
  Meso.Delay.entryH j.block (f.tableH j h)

def rows := 4*Forecast.high m (f.front j h)+7

def pivots := normal m (f.rows j h)

def screen := Renovate.limit m (f.pivots j h)

theorem h_table : h ≤ f.tableH j h :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem image_table : Rebuild.prepareH p h ≤ f.tableH j h := Nat.le_add_right ..

theorem change_table : f.readH j h ≤ f.tableH j h := Nat.le_add_left ..

theorem table_front : f.tableH j h ≤ f.front j h :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem read_front : f.readH j (f.tableH j h) ≤ f.front j h :=
  (Nat.le_add_left ..).trans (Nat.le_add_right ..)

theorem entry_front {a : ℕ} (ha : a ≤ j.block) :
    Meso.Delay.entryH a (f.tableH j h) ≤ f.front j h := by
  apply le_trans _ (Nat.le_add_left ..)
  unfold Meso.Delay.entryH
  gcongr

theorem predict_rows : Forecast.high m (f.front j h) ≤ f.rows j h := by unfold rows;omega

theorem front_rows : f.front j h ≤ f.rows j h :=
  (Forecast.increases ..).trans (f.predict_rows ..)

theorem originate : 4*Forecast.high m (f.tableH j h)+7 ≤ f.rows j h := by
  have ht := f.table_front j h
  unfold rows Forecast.high
  gcongr

theorem table_rows : f.tableH j h ≤ f.rows j h :=
  (f.table_front ..).trans (f.front_rows ..)

theorem rows_pivots : f.rows j h ≤ f.pivots j h := normal_le ..

theorem pivots_screen : f.pivots j h ≤ f.screen j h := Renovate.raised ..

theorem table_pivots : f.tableH j h ≤ f.pivots j h :=
  (f.table_rows ..).trans (f.rows_pivots ..)

theorem front_screen : f.front j h ≤ f.screen j h :=
  (f.front_rows ..).trans ((f.rows_pivots ..).trans (f.pivots_screen ..))

theorem h_screen : h ≤ f.screen j h :=
  (f.h_table ..).trans ((f.table_front ..).trans (f.front_screen ..))

end Rates

structure Profile (g : Gauge K) (c u h : ℕ) (z : Fin d → K) (x : Fin m → K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K) : Prop where
  alphabet : Stage.Alphabet g c z
  point : Stage.Bounded g u x
  dense : Dense g h L C R
  first : c ≤ u
  bound : u ≤ h
  cover : (m+1)*(2*c+7) ≤ h

namespace Profile

omit [DecidableEq K] in
theorem low (hp : Profile g c u h z x L C R) : 2 ≤ h :=
  (show 2 ≤ 2*c+7 by omega).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos m)).trans hp.cover)

theorem image (hp : Profile g c u h z x L C R) (f : Rates) (j : Design m n p)
    (hv : Small g ((m+1)*(2*c+7)) v) : Small g (f.tableH j h) (R*v) :=
  (Rebuild.image hp.dense.right (hv.mono hp.cover)).mono (f.image_table ..)

end Profile

structure Sitting (f : Rates) (j : Design m n p) (s : Lane m p)
    (g : Gauge K) (c u h : ℕ) (z : Fin d → K) (x : Fin m → K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
    (v : Probe p K) (l : Spool s n K) : Prop where
  profile : Profile g c u h z x L C R
  fits : s.Fits j.block
  good : Valid s j.single g c (f.tableH j h) (f.rows j h) L C R v l

namespace Sitting

theorem image (hs : Sitting f j s g c u h z x L C R v l) :
    Small g (f.tableH j h) (R*v) :=
  hs.profile.image f j (hs.good.safe.probe.mono (s.Y.allowance_le _))

theorem saved (hs : Sitting f j s g c u h z x L C R v l) :
    Small g (f.tableH j h) (R*l.u) := hs.profile.image f j hs.good.probe

theorem old (hs : Sitting f j s g c u h z x L C R v l) :
    Dense g (f.tableH j h) L C R := hs.profile.dense.mono (f.h_table ..)

theorem length (hs : Sitting f j s g c u h z x L C R v l) : s.delay ≤ j.block :=
  hs.fits.held.trans hs.fits.room

end Sitting

end Rank2.Forest.Epoch

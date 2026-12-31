import Rank2.Prime.Origin
import Rank2.Prime.Chart

/-! Moving frames and their nonedge defects are regular at the original point. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
    {a' : Left m (Ext K)} {b' : Right m (Ext K)} {C' : Mid m (Ext K)}
    {F' G' : Frames m (Ext K)}

def upper (F : Frames m K) (a' : Left m (Ext K)) (b' : Right m (Ext K)) :=
  tilted (mapFrames (inc K) F) a' b'

def lower (G : Frames m K) (a' : Left m (Ext K)) (b' : Right m (Ext K)) :=
  dual (mapFrames (inc K) G) a' b'

theorem at_down (hf : Framed a b s F G) (hi : s i = true) (hb : AM b' b) :
    At (down (mapFrames (inc K) G) b' i) 1 := by
  rw [←frame_down hf hi]
  exact ((AM.const (G i)).mul (hb.submatrix (Prod.mk i) id)) _ _

theorem at_across (hf : Framed a b s F G) (hi : s i = true) (ha : AM a' a) :
    At (across (mapFrames (inc K) F) a' i) 1 := by
  rw [←frame_across hf hi]
  exact ((ha.submatrix id (Prod.mk i)).mul (AM.const (F i))) _ _

theorem at_upper (hf : Framed a b s F G) (hi : s i = true)
    (ha : AM a' a) (hb : AM b' b) :
    AM (upper F a' b' i) (F i) := by
  intro u v
  fin_cases v
  · change At (b' (i,u) ()) (F i u 0)
    rw [hf.input i hi]
    exact hb _ _
  · simpa [upper,tilted,mapFrames] using ((At.const (F i u 1)).div
      (at_across hf hi ha) one_ne_zero)

theorem at_lower (hf : Framed a b s F G) (hi : s i = true)
    (ha : AM a' a) (hb : AM b' b) :
    AM (lower G a' b' i) (G i) := by
  intro u v
  fin_cases u
  · simpa [lower,dual,mapFrames] using ((At.const (G i 0 v)).div
      (at_down hf hi hb) one_ne_zero)
  · change At (a' () (i,v)) (G i 1 v)
    rw [hf.output i hi]
    exact ha _ _

theorem at_framed (hf : Framed a b s F G) (ha : AM a' a) (hb : AM b' b)
    (hl : Local a' C' b' s) :
    Framed a' b' s (upper F a' b') (lower G a' b') := by
  have hh := hf.map (inc K)
  exact frame_tilt (fun _ hi => orthogonal hh hi)
    (fun i hi => (hl.single i hi).first)
    (fun _ hi => (at_down hf hi hb).nonzero one_ne_zero)
    (fun _ hi => (at_across hf hi ha).nonzero one_ne_zero)

def newCells (F G : Frames m K) (a' : Left m (Ext K)) (C' : Mid m (Ext K))
    (b' : Right m (Ext K)) := cells (upper F a' b') C' (lower G a' b')

theorem at_cells (hf : Framed a b s F G)
    (ha : AM a' a) (hc : AM C' C) (hb : AM b' b) (hi : s i = true) (hj : s j = true) :
    AM (newCells F G a' C' b' i j) (cells F C G i j) :=
  ((at_lower hf hi ha hb).mul (hc.submatrix (Prod.mk i) (Prod.mk j))).mul (at_upper hf hj ha hb)

theorem at_defect (hf : Framed a b s F G)
    (ha : AM a' a) (hc : AM C' C) (hb : AM b' b) (hi : s i = true) (hj : s j = true) :
    At (defect (newCells F G a' C' b') i j) (defect (cells F C G) i j) := by
  have hh := at_cells hf ha hc hb hi hi
  exact (at_cells hf ha hc hb hi hj 1 1).sub
    ((at_cells hf ha hc hb hj hi 0 0).add ((hh 1 1).sub (hh 0 0)))

end Rank2.Prime

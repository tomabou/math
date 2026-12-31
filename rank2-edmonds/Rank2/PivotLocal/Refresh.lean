import Rank2.PivotLocal.Select

/-! Assemble the support scan, two span reductions and the numerical transfer update. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {m n p d s N w H G v t r b h k : ℕ}
  {I J A B E F K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
  [DecidableEq E] [DecidableEq F] {g : Gauge K}
  {D : Instance m I J K} {W : Finset (Line m)} {Y : Finset I} {Z : Finset J}
  {x y : Fin m → K} {v₀ : Data n p m K} {z : Fin d → K}
  {u : Kernel N s w H G} {V : Wire} {ξ : V K}
  {H' : ℕ}
  {c : Rig s n w H G H'}

open Flow Large.Batch.Tuning

namespace Rig

variable [Online.Address I] [Online.Address J] [Online.Numbered I] [Online.Numbered J]

def compactStep (c : Rig s n w H G H') (W : Finset (Line m))
    (hi : Fintype.card I ≤ s*s) (hj : Fintype.card J ≤ s*s) :
    Flow (Input m I J) (Original m I J) Unit :=
  (c.rows W J hi).bind fun Y => (c.cols W I hj).bind fun Z =>
    .exec (Advance.update c.engine W Y Z) ()

def refresh (c : Rig s n w H G H') (m : ℕ)
    (hi : Fintype.card I ≤ s*s) (hj : Fintype.card J ≤ s*s) :
    Code (Input m I J) (Original m I J) :=
  (((Flow.collectAll (W := Input m I J) (fun i : Line m =>
      Tests.neg (.isZero (.atIdx .snd i.1)))).map List.toFinset).bind
    (fun W => c.compactStep W hi hj)).finish

def peak (s n H G H' b : ℕ) :=
  panelPeak s n H G H' b + roof (s*s) H G b 66

theorem compact_ok (c : Rig s n w H G H') (hd : D.Small g b)
    (hx : Stage.Bounded g b x) (hb : 2 ≤ b)
    (hi : Fintype.card I ≤ s*s) (hj : Fintype.card J ≤ s*s)
    (hm : Fintype.card (Line m) ≤ s*s) (hw : Fintype.card W ≤ s)
    (hr : regular D.C (scales x)) (hs : Supported W (scales x)) :
    ∃ e Q, Elim.Pivot (D.value x) e Q ∧
      Holds (c.compactStep W hi hj) (height g) (D.data,x) (current D x Q).data ()
        (214*w) (peak s n H G H' b) := by
  obtain ⟨Y,hy,hY,h₁⟩ := c.rows_ok hd x hi hw
  obtain ⟨Z,hz,hZ,h₂⟩ := c.cols_ok hd x hj hw
  obtain ⟨e,Q,hQ,h₃⟩ := Advance.update_ok c.engine hd hx hb hi hj hm hw hy hz hr hs ⟨hY,hZ⟩
  have hx' := h₂.bind (f := fun Z => Flow.exec (Advance.update c.engine W Y Z) ())
    (exec_spec h₃ ())
  have hh := h₁.bind (f := fun Y => (c.cols W I hj).bind fun Z =>
    .exec (Advance.update c.engine W Y Z) ()) hx'
  exact ⟨e,Q,hQ,hh.weaken (by omega) (by unfold peak;omega)⟩

theorem price (c : Rig s n w H G H') (hm : Fintype.card (Line m) ≤ s*s) :
    m*2 ≤ w := by
  rw [line_size] at hm
  exact hm.trans ((Nat.le_mul_of_pos_right _ c.engine.pos).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 13)).trans c.engine.area))

theorem refresh_ok (c : Rig s n w H G H') (hd : D.Small g b)
    (hx : Stage.Bounded g b x) (hb : 2 ≤ b)
    (hi : Fintype.card I ≤ s*s) (hj : Fintype.card J ≤ s*s)
    (hm : Fintype.card (Line m) ≤ s*s) (hw : (footprint x).card ≤ s)
    (hr : regular D.C (scales x)) :
    ∃ e Q, Elim.Pivot (D.value x) e Q ∧
      Meets ((c.refresh m hi hj).run (height g) (D.data,x)) (current D x Q).data
        (221*w) (peak s n H G H' b) := by
  have hf := footprint_ok D x g
  obtain ⟨e,Q,hQ,hu⟩ := compact_ok c hd hx hb hi hj hm
    ((Fintype.card_coe _).le.trans hw) hr (footprint_support x)
  have hh := (hf.bind (f := fun W => c.compactStep W hi hj) hu).finish
  have h := c.price hm
  exact ⟨e,Q,hQ,hh.weaken (by omega) (Nat.zero_max _).le⟩

end Rig
end Rank2.PivotLocal

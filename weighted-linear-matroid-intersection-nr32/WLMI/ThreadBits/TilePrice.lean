import WLMI.ThreadBits.TileQuery
import WLMI.ThreadBits.PopLaw
import WLMI.Height.Tables

/-! # Heights of both operands in a block of simultaneous queries -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace WLMI.ThreadBits.TileChecks
open WLMI.History WLMI.Height WLMI.Model WLMI.Chase WLMI.Ordering
open WLMI.PivotBits WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b l j m r w h u χ : ℕ} {x : V} {B : Panel.Pack K n d k}
    {α : Weave.Good K l} {J : Bands.Rack K n h}


def price (C : Machine K) (d k b : ℕ) := b+b+C.g.loss+(d+k)

theorem input_le (C : Machine K) (d k b : ℕ) : b ≤ price C d k b := by
  unfold price
  omega

omit [DecidableEq K] in
theorem tile {g : Gauge K} {A : Tab K k d} (ha : Table g (Matrix.of A) b)
    (R : Perm k) (lo w : ℕ) : Table g (Matrix.of (Bands.slice A R lo w)) b := by
  obtain ⟨s,hs,hd,he⟩ := ha
  refine ⟨s,hs,hd,?_⟩
  intro t j
  simp only [Matrix.of_apply,Bands.slice]
  rcases pieceOrZero A R (lo+t.val) j with hz | ⟨v,heq⟩
  · rw [hz,mul_zero]; exact g.zero _
  · rw [heq]; exact he v j

omit [DecidableEq K] in
theorem inputs {g : Gauge K} (hn : 0 < n) (z : Bands.Block K n d k l m)
    (hv : Joint g (Values z.2.1.box) b) :
    Table g (Matrix.of (Bands.inputs hn z)) b := by
  obtain ⟨s,hs,hd,he⟩ := Panels.plainLeft hv
  exact ⟨s,hs,hd,fun i j => he (Bands.takeRow hn z.2.1 (z.2.2 i)) j⟩

theorem firstHeight (hn : 0 < n) (W : Bands.Tile K l d k m u χ) (z : Bands.Place K n d k l m)
    (hx : z.1.1 = α.val) (hv : Joint C.g (Values z.1.2.1.box) b) :
    Table C.g (Matrix.of (Bands.first hn W z)) (price C d k b) := by
  unfold Bands.first
  rw [hx,W.first.ok α]
  have hh := (inputs hn z.1 hv).times
    (Panels.transpose (tile (Panels.P hv) z.1.2.1.sorting z.2 u))
  rw [Fintype.card_fin] at hh
  exact hh

theorem raise {A : Tab K m n} (ha : Table C.g (Matrix.of A) b) (hj : b ≤ j) :
    Table C.g (Matrix.of A) j := by
  obtain ⟨s,hs,hd,he⟩ := ha
  exact ⟨s,hs,C.g.mono hj hd,fun i j => C.g.mono hj (he i j)⟩

end WLMI.ThreadBits.TileChecks

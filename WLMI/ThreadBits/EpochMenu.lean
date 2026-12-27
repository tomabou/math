import WLMI.ThreadBits.EpochSeek
import WLMI.ThreadBits.EpochPass

/-! # Closing every branch of the dimension-dependent menu -/
noncomputable section
namespace WLMI.ThreadBits.EpochChecks
open WLMI.History WLMI.Height WLMI.Panel WLMI.Epoch WLMI.Model
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b τ l j m r a h b₀ j₀ M χ : ℕ} {J : Bands.Rack K n h}
    {E : Engine J d k l b₀ j₀ M χ τ} {α : Weave.Good K l} {w : Base K n d}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open WLMI.Chase (Node)
open WLMI.Twin (pair same)
open WLMI.ThreadBits.Readers (Access Any Device Place Fixed Piped)

variable {W : Menu.Supply n d k h l χ} {f : ℕ}

theorem MenuReady.tiles (hR : MenuReady C α W a j) (c : Menu.Choice n k f M j₀ b₀)
    (i : ℕ) (hi : i < j₀) :
    Good C α (cost C.g n d k a d) j (W.tiles c (world K) i hi) := by
  have hx : 2*2^i ≤ 2^j₀ := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hi
  have hh : 2*(b₀*2^i) = b₀*(2*2^i) := by ring
  have hb := c.nonzero W.hn
  have hs := hR.stock (m:=2*(b₀*2^i)) (w:=2*2^i) (by change 0 < 2*(b₀*2^i); positivity) W.positive
    (by change 0 < 2*2^i; positivity)
    (by rw [hh]; exact (Nat.mul_le_mul_left b₀ hx).trans (c.arm.trans W.rows)) W.cols (by rw [hh]; exact c.thin W.pos W.wide hx)
      (W.panel (hx.trans c.width))
  exact ⟨W.tiles_ok c (world K) (world K) C.link i hi,hs.1,hs.2⟩

theorem MenuReady.assemble (hR : MenuReady C α W a j) (L : Laws C)
    (c : Menu.Choice n k f M j₀ b₀) :
    Ready C α (Menu.assemble W c (W.press (world K)) (W.tiles c (world K)))
      (cost C.g n d k a d) j := by
  have hm := Twin.Proofs.WLMI.Bands.rack C.link (hn:=W.hn) W.hn W.near
  have he := Menu.assembly_ok W c (world K) (world K) C.link
  have hJ := balanced (K:=K) W.hn W.near
  refine ⟨hm,he,hJ.forest,press (W:=W) (Mixed.Stock.mono hR.stock
    (TileChecks.input_le C d k _) le_rfl),hR.fee,?_⟩
  exact hJ.seek hm he L (pipe hJ L hm W.hn _ _ _ (hR.tiles c)
    c.pos c.split.le hR.width hR.query)

theorem MenuReady.run (hR : MenuReady C α W a j) (L : Laws C) (T : ℕ)
    (hb : Joint C.g (BaseCells w) a) (x : Launch K n d l)
    (hx : x.1 = α.val) (hs : Saved w k x.2.2.1.2.1 x.2.2.1.2.2) :
    C.safe j (tree (Menu.program (K:=K) W T))
      ((domainOf (Twin.Proofs.WLMI.Menu.program C.link W T)).repr x) ∧
    (let y := ((Menu.program W T).run x).1; Saved w k y.2.1 y.2.2) := by
  refine ⟨choose W T _ ?_,menu_safe T W x hs α hx⟩
  intro i
  exact (hR.assemble L (W.chosen (min_le_right i.val (k^2)))).phase L T hb x hx hs

end WLMI.ThreadBits.EpochChecks
end

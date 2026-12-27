import WLMI.ColorHeight.NearTerms
import WLMI.ThreadBits.EpochBudget

/-! # Uniform charges before and after calling the selected rectangular products -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open WLMI.Height WLMI.Flag.Tiers WLMI.Skin
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def panelBill (x : Sample) :=
  let d := LongRun.room x.n x.r
  PivotBits.Wide.cost x.C.g x.n d (Long.buffer x.r) (LongRun.base x.C x.n x.r x.i x.b) d

def menuBill (x : Sample) :=
  max (2 * Long.buffer x.r)
    (max (Panels.fee x.C.g (Long.buffer x.r) (panelBill x))
      (Panels.queryFee x.C (LongRun.room x.n x.r) (Long.buffer x.r) (panelBill x)))

theorem menuCap : Cap menuBill := by
  clock_bound

def stockBill (x : Sample) :=
  TileChecks.price x.C (LongRun.room x.n x.r) (Long.buffer x.r) (panelBill x)

theorem stockCap : Cap stockBill := by
  clock_bound

/-- This is the input height of the calls, independent of which formulas implement them. -/
def stockFee (_F : Sharp) (_Z : Spine.Supply) (_M : MM.Shapes) (_S : MM.Square) (_D : ℕ) :=
  stockCap.upper

theorem stockFee_poly (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (D : ℕ) :
    Poly (stockFee F Z M S D) :=
  stockCap.poly

def inside (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (i u : ℕ) :=
  max ((innerCap F Z M S).upper i) (max (menuCap.upper i) u)

/-- u is the inner allowance used to execute the supplied products. -/
def totalFee (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (_D i u : ℕ) :=
  charged F Z M S i (inside F Z M S i u)

theorem totalFee_poly (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (D : ℕ)
    {f : ℕ → ℕ} (hf : Poly f) : Poly (fun i => totalFee F Z M S D i (f i)) :=
  charged_poly F Z M S ((innerCap F Z M S).poly.sup (menuCap.poly.sup hf))

variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {i j k q w r L u D : ℕ} {O : Origin K (samples L) r} {F : Sharp} {Z : Spine.Supply}
    {M : MM.Shapes} {S : MM.Square} {A : Menu.Stock (samples L) L (L^D)}

theorem Allowance.menu (P : Allowance C O F Z M S i j k q w)
    (hs : Flag.Distinct O.s) (av : Mixed.Stock C ⟨O.s,hs⟩ (stockFee F Z M S D i) u A)
    (hm : max (menuCap.upper i) u ≤ k)
    {n v J : ℕ} (e : Long.Region n r v J L) (ho : ¬ Skin.Local.close n r) (hn : n ≤ i) :
    EpochChecks.MenuReady C ⟨O.s,hs⟩ (e.supply A ho) (LongRun.base C n r i (heightAt C O i)) k := by
  let x := P.atSize e.pos e.hr e.big hn
  obtain ⟨hb,hu⟩ := max_le_iff.mp hm
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ((menuCap.holds x).trans hb)
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  exact ⟨h₁.trans (Nat.lt_two_pow_self).le,h₃,h₄,av.mono (stockCap.holds x) hu⟩

end WLMI.ThreadBits.Digits

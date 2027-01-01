import WLMI.ThreadBits.EpochLook
import WLMI.ThreadBits.ReaderLine
import WLMI.ThreadBits.TileSolo

/-! # Ports, site tests, and seed invariants for a single crossing -/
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

abbrev node (n : ℕ) : Link (Node n) (Node n) := Twin.sum same same
abbrev deck (hm : Mirror C J) (hn : 0 < n) (d k l : ℕ) :=
  domainOf (Twin.Proofs.WLMI.Bands.startNode C.link J J hm hn (d:=d) (k:=k) (l:=l))

def On (C : Machine K) (α : Weave.Good K l) (b : ℕ) (x : Bands.Deck J d k l) :=
  x.1 = α.val ∧ Joint C.g (Values x.2.1.box) b

def Row (C : Machine K) (j : ℕ) (z : Delay.Vec K m) :=
  ∀ i, C.small j (C.code (z i))

theorem site (J : Bands.Rack K n h) (d k l lo w : ℕ) :
    plain (tree (Bands.site J d k l lo w).code.program) := rfl

theorem Balanced.cross (hJ : Balanced J) (L : Laws C) (hm : Mirror C J) (hn : 0 < n)
    (α : Weave.Good K l) (d k M χ lo u b j : ℕ) :
    Access C j (deck hm hn d k l) (On C α b) (deck hm hn d k l) (On C α b) (node n)
      (Pending.vec C (d+k)) (Row C j) (Bands.crossing J d k l M χ lo u) := by
  refine ⟨Twin.Proofs.WLMI.Bands.crossing C.link J J hm d k l M χ lo u, site J d k l (lo+u) u,rfl,
    hJ.check d k l,hJ.edit d k l,fun _ h => h,fun _ _ h => h,?_⟩
  intro x v z _ hz
  apply C.seq (C.free rfl)
  apply hJ.look L l lo u _ _ hz
  threadOut C
  erw [C.out_snd]
  rfl

theorem Balanced.solo (hJ : Balanced J) (L : Laws C) (hm : Mirror C J) (hn : 0 < n)
    (α : Weave.Good K l) (χ lo : ℕ) (hw : M ≤ 2*k) (hf : Panels.queryFee C d k b ≤ j) :
    Access C j (deck hm hn d k l) (On C α b) (deck hm hn d k l) (On C α b) (node n)
      (node n) Any (Bands.solo J hn d k l M χ lo) := by
  refine ⟨Twin.Proofs.WLMI.Bands.solo C.link J J hm hn d k l M χ lo,site J d k l lo M,rfl,
    hJ.check d k l,hJ.edit d k l,fun _ h => h,fun _ _ h => h,?_⟩
  intro x v z hx _
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    threadOut C
    exact C.mono (Panels.queryCode hn x.2.1 lo M hx.2 z)
      (by unfold Panels.queryFee at hf; omega)
  apply C.mono _ hf
  apply hJ.look L l lo M _ _ (Panels.queryHeight hn x.2.1 lo hw hx.2 z)
  threadOut C
  exact C.repr (p:=Bands.queryCode hn lo M) (Twin.Proofs.WLMI.Bands.queryCode C.link hn lo M)
    (x.2.1,z)

end WLMI.ThreadBits.EpochChecks
end

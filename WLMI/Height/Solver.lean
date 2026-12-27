import WLMI.Height.Instances

/-! # Unconditional path contracts for the concrete recursive solvers -/
noncomputable section
namespace WLMI.Height.Origin
open WLMI.Gauss WLMI.Flag WLMI.Flag.Tiers WLMI.Skin WLMI.Model WLMI.LV WLMI.Height.Flow

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {o : Twin.World} {n l R t a b c u J j k g D N h L i s d B : ℕ}
  {F : Sharp} {W : Spine.Supply} {M : MM.Shapes} {S : MM.Square}

section
variable (O : Origin o.El (samples J) R) (h : Skin.Local.Size n R u J)

theorem localLift {w : Flag.Range} (hs : s ≤ n)
    (p : Split.CallBound s R (samples J) (policy J d) w a b c) (hd : d < 4)
    (hb : b ≤ Tiers.risk J 3) :
    O.wCut ((Skin.Local.lift F h hs p hd hb).program o) := by
  dsimp only [Skin.Local.lift,Split.CutBound.weaken]
  apply O.wCompiled
  apply selects

theorem localAdaptive : O.wCut ((Skin.Local.adaptive F W M S h).program o) := by
  dsimp only [Skin.Local.adaptive]
  apply O.wAdaptive
  intro s hp hs
  dsimp only [Split.CutBound.weaken]
  apply O.localLift

theorem localRun : O.WideLoop ((Skin.Local.run F W M S h).program o) := by
  dsimp only [Skin.Local.run,Split.CallBound.weaken]
  apply O.wBuild
  · unfold Skin.Local.equipment
    apply O.nearPlot
  · dsimp only [Skin.Local.open_child,Split.CutBound.weaken]
    apply O.localLift
  · apply O.localAdaptive
end

section
variable (O : Origin o.El (samples L) R) (p : Long.Rates F W M S L B)
    (e : Long.Region n R u J L) (Z : Menu.Stock (samples L) L (L^D))

theorem longLift {w : Flag.Range} (hi : i < 100) (hs : s ≤ n)
    (hc : Split.CallBound s R (samples L) (Long.plan J L i) w a b c)
    (hb : b ≤ Long.risk J L i) :
    O.wCut ((p.lift e hi hs hc hb).program o) := by
  exact O.wCompiled hc (fun o => Skin.Local.nearKit (K:=o.El) F e.hr n) (by together [])
    (fun o => Far.look (K:=o.El)) (by intro i j he; together [])
    e.pos e.letters (e.bridge hi) hs (selects F e.hr n)

theorem longAdaptive (hi : i < 100) : O.wCut ((p.adaptive e Z hi).program o) := by
  dsimp only [Long.Rates.adaptive]
  apply O.wAdaptive
  intro s hp hs
  dsimp only [Split.CutBound.weaken]
  apply O.longLift

theorem advance (hi : i < 100)
    (hc : Long.Whole (Long.child n R u J) R u J L B D i) :
    O.WideLoop ((p.advance e Z hi hc).program o) := by
  dsimp only [Long.Rates.advance,Split.CallBound.weaken]
  apply O.wBuild
  · exact O.farPlot (Skin.Local.nearSelect F e.hr e.pos) (Skin.Local.nearKit F e.hr n)
      (Three.gear e.pos) e.room_draw e.cut_le (e.planning (i+1)) e.letters
  · dsimp only [Long.Rates.opening,Split.CutBound.weaken]
    apply O.longLift
  · apply O.longAdaptive

theorem compact (ho : Skin.Local.close n R) (i D : ℕ) :
    O.WideLoop ((p.compact e ho i D).program o) := by
  dsimp only [Long.Rates.compact,Split.CallBound.weaken,Long.relax]
  apply O.localRun

theorem solve (hi : i ≤ 100) (hs : n ≤ R*u^i) :
    O.WideLoop ((p.solve e Z hi hs).program o) := by
  cases i with
  | zero =>
    dsimp only [Long.Rates.solve,Nat.recAux]
    apply O.compact
  | succ i =>
    dsimp only [Long.Rates.solve,Nat.recAux]
    split
    · apply O.compact
    · apply O.advance

end

section
variable (O : Origin o.El (samples J) R) {V X : ℕ}

theorem dRespond (h : Pool F M S n J u V X) (hd : d+1 ≤ 6) :
    O.dCut ((h.respond hd).program o) := by
  dsimp only [Pool.respond]
  apply O.dAdaptive
  intro s hp hs
  dsimp only [Flag.CutBound.weaken]
  apply O.dCompiled

theorem dBegin (h : Pool F M S n J u V X) (hd : d+1 ≤ 6) (hk : k ≤ n)
    (hs : 0 < k → Tiers.Solves (startSize n k J) J d X) :
    O.dOpen ((h.beginning hd hk hs).opening.program o) := by
  cases k with
  | zero =>
    exact O.dBase (P:=policy J (d+1)) (fun o => h.ff (K:=o.El) 0 hk) (by together [])
  | succ k =>
    have hj := h.logarithm
    have hf := fits (show n ≤ 2^J by omega) hd (show d < d+1 by omega)
    let hc := CallBound.lift (hs (by omega)) (fun o => h.gl (K:=o.El)) (by together [])
      h.positive (sample_large hj) hf (show startSize n (k+1) J ≤ n from min_le_left ..)
    exact O.dOpening (fun o => h.ff (K:=o.El) (k+1) hk) (by together []) hc
      (O.dCompiled (hs (by omega)) (fun o => h.gl (K:=o.El)) (by together [])
        h.positive (sample_large hj) hf (min_le_left ..))

theorem dProceed (h : Pool F M S n J u V X) (hd : d+1 ≤ 6) (hk : k ≤ n)
    (ht : n^2*u^3 ≤ (k+1)*V) (hs : 0 < k → Tiers.Solves (startSize n k J) J d X) :
    O.DenseLoop ((h.proceed hd hk ht hs).program o) := by
  dsimp only [Pool.proceed,Flag.CallBound.weaken]
  apply O.dBuild
  · apply O.dBegin
  · apply O.dClosing
    apply O.dRespond

theorem paired (F : Sharp) (M : MM.Shapes) (S : MM.Square)
    (hn : 0 < n) (hu : n ≤ u^10) (hj : n+n+n ≤ 2^J) :
    O.DenseLoop ((Tiers.paired F M S hn hu hj).program o) := by
  dsimp only [Tiers.paired,Flag.CallBound.weaken,Pool.top,Pool.climb]
  apply O.dProceed

end

/-- The actual call from a factored layer to the dense solver. -/
theorem borrow {P : Policy} {window : Flag.Range} (O : Origin o.El l R)
    (B : ∀ o : Twin.World, MM.Product o.El n n R t) (eB : coherent% B)
    (p : Flag.CallBound n l P window a b c)
    (x : Skin.Message o.El n R l) (hx : O.wIn x)
    (v : ((Split.borrow B eB p).program o).Space) :
    let y : Flag.Message o.El n l := (x.1,Skin.view x.2.1,x.2.2)
    O.dIn y ∧ out ((Split.borrow B eB p).program o) x v = out (p.program o) y v := by
  exact ⟨⟨hx.1,ProgramPath.switch hx.2⟩,input (Split.messageCode (B o)) (p.program o) x v⟩

end WLMI.Height.Origin
end

import WLMI.ThreadBits.EpochPlain

/-! # Conditioning a whole guarded epoch on the tape-independent search bound -/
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

abbrev Mirror (C : Machine K) (J : Bands.Rack K n h) :=
  Twin.Records.WLMI.Bands.Rack C.link J J

abbrev port (hm : Mirror C J) (E : Engine J d k l b₀ j₀ M χ τ) :=
  codomainOf (Twin.Proofs.WLMI.Epoch.startCode C.link J J hm
    (d:=d) (k:=k) (l:=l) (n:=n) (h:=h) E.hn E.hh)

structure Ready (C : Machine K) (α : Weave.Good K l)
    (E : Engine J d k l b₀ j₀ M χ τ) (b j : ℕ) : Prop where
  rack : Mirror C J
  twin : Twin.Records.WLMI.Epoch.Engine C.link rack E E
  forest : TotalTrees.Plain J.tree
  press : Panels.Ready C α E.press b j
  price : Panels.fee C.g k b ≤ j
  search : ∀ (x : Raw J d k l), x.1.1 = α.val → Joint C.g (Values x.2.1.2.B) b →
    C.safe j (tree (Epoch.seek E (Epoch.bound n))) ((port rack E).repr x)

theorem Ready.follow (he : Ready C α E (cost C.g n d k a d) j)
    (L : Laws C) (T : ℕ) (hb : Joint C.g (BaseCells w) a) (x : Reply J d k l)
    (hx : x.1.1.1 = α.val) (hs : Safe w x.1.2.1.2) :
    C.safe j (tree (Epoch.followCode E (Epoch.bound n) T).program)
      ((domainOf (Twin.Proofs.WLMI.Epoch.parametersCode C.link he.rack)).repr x) := by
  apply C.seq _ (C.free (cont he.forest d k l _))
  apply C.pair (C.free rfl)
  apply Runs.use _ (Runs.plain rfl (C.repr (p:=Epoch.parametersCode)
    (Twin.Proofs.WLMI.Epoch.parametersCode C.link he.rack) x))
  exact he.press.undo L E.hk T he.price hb (Epoch.parameters x) hx hs

theorem Ready.step (he : Ready C α E (cost C.g n d k a d) j)
    (L : Laws C) (T : ℕ) (hb : Joint C.g (BaseCells w) a) (x : Raw J d k l)
    (hx : x.1.1 = α.val) (hs : Safe w x.2.1.2) :
    C.safe j (tree (Epoch.step E (Epoch.bound n) T)) ((port he.rack E).repr x) := by
  apply C.seq (C.pair (C.free rfl) (he.search x hx (hs.height hb)))
  erw [C.out_pair, C.out_copy]
  erw [L.run (Twin.Proofs.WLMI.Epoch.seek C.link he.rack E E he.twin (Epoch.bound n))]
  exact he.follow L T hb (x,_) hx hs

end WLMI.ThreadBits.EpochChecks
end

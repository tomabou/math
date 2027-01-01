import WLMI.ThreadBits.SeatEntries
import WLMI.ThreadBits.SeatBuild

/-! # The one final rectangular product of the warm preparation -/
noncomputable section
namespace WLMI.ThreadBits.Seats
open WLMI.History WLMI.Model WLMI.Gauss WLMI.Copanel WLMI.Skin WLMI.Height WLMI.Layer
open WLMI.Twin (tree Value draw)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r t u v b j a l p s d : ℕ} {A : Skin.Pack K n r} {x : Copanel.Task K n r}
    {z : Copanel.Seat K n r} {Q : Copanel.Select K n r u} {T : Skin.Kit K n r t}
    {B : MM.Product K n n r v} {F : MM.Family s s s (s+s+d)}
set_option maxRecDepth 4096
set_option maxHeartbeats 240000

abbrev warmInput (C : Machine K) (n r : ℕ) :=
  Twin.pair (Wide.pack C n r) (Twin.pair (Shape.wt n) (Shape.wt (n+n)))

def LastProduct (C : Machine K) (B : MM.Product K n n r v) (a j : ℕ) :=
  ∀ (X : Mat K n r) (Y : Mat K r n), Table C.g Y a → Product.Charged C j B X Y

theorem Small.expand (hz : Small C z a b) (h : Wide.Returning C F T) (hq : Selector C F Q)
    (hl : LastProduct C B a j) :
    C.safe j (tree (Copanel.tableCode B).program) ((result h hq).repr z) := by
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free rfl)
  apply Runs.use _ _ (hl (Copanel.second z.N z.f z.g) z.Y hz.y)
  apply Runs.pair
  · apply Runs.plain rfl
    simp only [id,Build.limit]
    threadOut C
    erw [C.repr (p:=Copanel.splitCode) (Twin.Proofs.WLMI.Copanel.splitCode C.link)
      (z.N,z.f,z.g)]
    rfl
  · exact Runs.plain rfl (by threadOut C; rfl)

theorem Small.start (hz : Small C z a b) (h : Wide.Returning C F T) (hq : Selector C F Q)
    (hl : LastProduct C B a j) (x y : History.V) :
    C.safe j (tree (Copanel.startCode B).program)
      (.prod x (.prod y ((result h hq).repr z))) := by
  apply C.pair _ (C.free rfl)
  apply C.pair _ (C.free (fork (fork (cat rfl (scores _ _)) rfl) rfl))
  apply C.seq (C.free rfl)
  threadOut C
  exact C.pair (C.pair (hz.expand h hq hl) (C.free rfl)) (C.free rfl)

theorem runSet (h : Wide.Returning C F T) (hq : Selector C F Q)
    (hl : LastProduct C B (basisCost C r b) j) (hf : prepareFee C F n r l b ≤ j)
    (x : Copanel.Input K n r) (ha : PackOK C.g l b x.1) :
    C.safe j (tree (Copanel.setCode Q T B).program) ((warmInput C n r).repr x) := by
  let y := Layer.double x.2.1
  let w := Copanel.net x.2.2 y
  have hp := (prepare h hq ha w).mono hf
  have hz := (task h ha w).seat Q
  apply Runs.use _ _ (Small.start (z:=Copanel.prepare Q T x.1 w) hz h hq hl
    ((Shape.wt (n+n)).repr (K:=ℚ) w) ((Shape.wt n).repr (K:=ℚ) y))
  apply Runs.pair
  · apply Runs.plain rfl
    simp only [Build.limit]
    threadOut C
    erw [C.repr (p:=Layer.doubleCode) (Twin.Proofs.WLMI.Layer.doubleCode C.link) x.2.1]
    exact C.repr (p:=Copanel.netCode) (Twin.Proofs.WLMI.Copanel.netCode C.link) (x.2.2,y)
  apply Runs.pair
  · apply Runs.plain rfl
    threadOut C
    exact C.repr (p:=Layer.doubleCode) (Twin.Proofs.WLMI.Layer.doubleCode C.link) x.2.1
  apply Runs.seq _ hp
  apply Runs.plain rfl
  simp only [Build.limit]
  threadOut C
  erw [C.repr (p:=Layer.doubleCode) (Twin.Proofs.WLMI.Layer.doubleCode C.link) x.2.1,
    C.repr (p:=Copanel.netCode) (Twin.Proofs.WLMI.Copanel.netCode C.link) (x.2.2,y)]
  rfl

end WLMI.ThreadBits.Seats
end

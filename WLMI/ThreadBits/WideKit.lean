import WLMI.ThreadBits.WoodPair

/-! # A common interface for both sizes of the wide transfer kit -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.ThreadBits.Woodbury
open WLMI.Twin (tree)
variable {K : Type} [Field K] [DecidableEq K]
variable {n r t b k a d s c l u : ℕ}

structure Ready (C : Machine K) (F : MM.Family a a a (a+a+d)) (T : Skin.Kit K n r t) : Prop where
  mirror : Twin.Records.WLMI.Skin.Kit C.link T T
  one : Stock C F (r+r) T.front T.inner T.invert
  two : ∀ {b l c u} {X U : Mat K n r} {Y V : Mat K r n},
    Table C.g X b → Table C.g U l → Table C.g Y c → Table C.g V u →
    C.safe (bothFee C F n r b l c u) (tree T.two.program) ((both C n r).repr (X,U,Y,V))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem concrete (C : Machine K) (L : Laws C) (F : MM.Family a a a (a+a+d)) (ha : 0 < a)
    (hr : 0 < r) (n : ℕ) :
    Ready C F (Skin.kit (Gauss.scheme F ha _) (Fast.stretch_pos F _) hr n) := by
  let R := Gauss.scheme (K:=K) F ha (2*(r+r))
  have e := Twin.Proofs.WLMI.Gauss.scheme C.link F ha (2*(r+r))
  refine ⟨Twin.Proofs.WLMI.Skin.kit C.link R R e (Fast.stretch_pos F _) hr n,?_,?_⟩
  · exact stock C L F ha (by omega) (by omega) _ _ _ rfl rfl rfl
  · intro b l c u X U Y V hx hu hy hv
    apply Woodbury.pair _ hx hu hy hv
    exact stock C L F ha (by omega) le_rfl _ _ _ rfl rfl rfl

theorem near (C : Machine K) (L : Laws C) (F : Flag.Tiers.Sharp) (hr : 0 < r) (n : ℕ) :
    Ready C (a:=1000) (d:=251) F (Skin.Local.nearKit F hr n) :=
  concrete C L (a:=1000) (d:=251) F (by decide) hr n

end WLMI.ThreadBits.Wide

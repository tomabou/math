import WLMI.ThreadBits.PickLens

/-! # The column-profile selector and its additional rectangular product -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (tree Joint Value)
open PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n r l t a b c u J j k g D m i s d e h N L : ℕ}
  {O : Origin K l r} {x y : History.V}

open Wide
variable {F : MM.Family a a a (a+a+d)}

structure Select (C : Machine K) (F : MM.Family a a a (a+a+d))
    (Q : Copanel.Select K n r t) : Prop where
  mirror : Twin.Records.WLMI.Copanel.Select C.link Q Q
  query : ∀ {b} (Y : Mat K r (n+r)) (w : Wt (n+r)), Table C.g Y b →
    C.safe (Wide.queryFee C F r b) (tree Q.code.program)
      ((Picker.matrixWeight C (n+r) r).repr (Y,w))
  mul : ∀ {b} (A : Sq K r) (Y : Mat K r (n+r)), Table C.g Y b →
    Product.Charged C (Product.fee C F.rule (r+r) b) Q.mul A Y

theorem concrete (C : Machine K) (L : Laws C) (F : MM.Family a a a (a+a+d)) (ha : 0 < a)
    (hr : 0 < r) (hn : 0 < n) :
    Select C F (Copanel.select (Gauss.scheme F ha _) (Fast.stretch_pos F _) hr hn) := by
  let R := Gauss.scheme (K:=K) F ha (2*(r+r))
  have er := Twin.Proofs.WLMI.Gauss.scheme C.link F ha (2*(r+r))
  have h₁ : r ≤ r+r := by omega
  have h₂ : 0 < r+r := by omega
  refine ⟨Twin.Proofs.WLMI.Copanel.select C.link R R er (Fast.stretch_pos F _) hr hn,?_,?_⟩
  · intro b Y w h
    let i : Fin (n+r) := ⟨0,by omega⟩
    let E := Gauss.fast (K:=K) F ha h₂ h₁ le_rfl
    have hp : r+r ≤ 2^(LV.logR r) := by
      rw [← two_mul]; exact Nat.le_pow_clog (by decide) _
    let U := Reduce.Sort.order (K:=K) i (LV.logR r) h₂ hp
    have f : Picker.Format C E U (queryFee C F r b) b := by
      refine ⟨?_,le_max_left ..,Twin.Proofs.WLMI.Gauss.fast C.link F ha h₂ h₁ le_rfl,
        Twin.Proofs.WLMI.Reduce.Sort.order C.link i (LV.logR r) h₂ hp,
        Picker.sorting i _ h₂ hp⟩
      intro A hx
      exact (Inverse.run_fast C F ha h₂ h₁ le_rfl (X:=A) hx).mono (le_max_right ..)
    exact Picker.select_safe L i f _ _ h ((n+r)/r+1)
  · intro b A Y h
    exact (returning C L F ha hr (n+r)).back A Y h

theorem select (C : Machine K) (L : Laws C) (F : Flag.Tiers.Sharp)
    (hr : 0 < r) (hn : 0 < n) :
    Select C (a:=1000) (d:=251) F (Skin.Local.nearSelect F hr hn) :=
  concrete C L (a:=1000) (d:=251) F (by decide) hr hn

end WLMI.ThreadBits.Scanning

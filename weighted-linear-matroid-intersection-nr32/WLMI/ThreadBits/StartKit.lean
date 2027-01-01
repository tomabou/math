import WLMI.ThreadBits.Sandwich
import WLMI.ThreadBits.CheckedInverse
import WLMI.SetupHeight.ThreadCall

/-! # The products and inverse used in the initial coordinate presentation -/
noncomputable section
namespace WLMI.ThreadBits.Start
open WLMI.History WLMI.Height WLMI.Gauss
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n r t b j l R : ℕ}

def fee (C : Machine K) (Q : MM.Square) (r b : ℕ) := Product.fee C Q.rule (r+r) b
def check (C : Machine K) (Q : MM.Square) (r b : ℕ) := Inverse.price C (a:=2) (d:=1) Q (r+r) b

structure Equipped (C : Machine K) (Q : MM.Square) (T : Skin.Kit K n r t) : Prop where
  front : ∀ {b} (X : Mat K n r) (Y : Sq K r), Table C.g X b →
    Product.Charged C (fee C Q r b) T.front X Y
  inner : ∀ {b} (X : Mat K r n) (Y : Mat K n r), Table C.g Y b →
    Runs C (fee C Q r b) (tree T.inner.program) (.prod (C.matrix X) (C.matrix Y)) (C.matrix (X*Y))
  invert : ∀ {b} (X : Sq K r), Table C.g X b →
    Runs C (check C Q r b) (tree T.invert.program) (C.matrix X) (C.matrix (X⁻¹ : Sq K r))

theorem equip (C : Machine K) (L : Laws C) (Q : MM.Square) (hr : 0 < r) (n : ℕ) :
    Equipped C Q (Skin.Final.startKit Q hr n) := by
  let m := Dummy.size r n
  let T := Skin.Final.startKit (K:=K) Q hr n
  let P := Gauss.scheme (K:=K) (a:=2) (d:=1) Q (by decide) (2*(r+r))
  have hr' : 0 < r+r := by omega
  have hm : r+r ≤ m+(r+r) := by omega
  have h₁ : r ≤ r+r := by omega
  have h₂ : m ≤ m+(r+r) := by omega
  obtain ⟨_,_,ei,ec,_⟩ := Twin.Proofs.WLMI.Skin.Final.startKit Q C.link hr n
  constructor
  · intro b X Y hx
    let W := Fast.wide P hr' hm
    apply Product.tall C (MM.padProduct h₁ h₂ h₁ W) X Y
    apply Product.pad C h₁ h₂ h₁ W
    exact Product.fast C (a:=2) (d:=1) Q (by decide) hr' hm
      (.inr (hx.transpose.resize _ _))
  · intro b X Y hy
    refine ⟨?_,C.repr (p:=T.inner) ei (X,Y)⟩
    let W := MM.sandwich P hr' hm
    apply Product.pad C h₁ h₁ h₂ W
    exact Product.sandwich C (a:=2) (d:=1) Q (by decide) hr' hm
      (.inr (hy.resize _ _))
  · intro b X hx
    exact ⟨Inverse.invert C L (a:=2) (d:=1) Q (by decide) hr' h₁ hx,
      C.repr (p:=T.invert) ec X⟩

end WLMI.ThreadBits.Start

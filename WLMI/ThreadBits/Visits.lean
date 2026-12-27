import WLMI.ThreadBits.Types

/-! # Visiting a solver on exactly the dictionaries generated from one origin -/
noncomputable section
namespace WLMI.ThreadBits
open History Height LV WLMI.Flag WLMI.Skin
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {n r l k j : ℕ}
  {O : Origin K l r} {C : Machine K}

def Wide (C : Machine K) (O : Origin K l r) (k : ℕ) (p : Skin.Call K n r l) :=
  ∀ x, O.wIn x → JTrace C k p ((Shape.wIn C n r l).repr x)

def Dense (C : Machine K) (O : Origin K l r) (k : ℕ) (p : Flag.Call K n l) :=
  ∀ x, O.dIn x → JTrace C k p ((Shape.dIn C n l).repr x)

def SendWide (C : Machine K) (O : Origin K l r) (k : ℕ) (p : Skin.Return K n r l) :=
  ∀ x, O.wIn x → JTrace C k p ((Shape.wIn C n r l).repr x)

def SendDense (C : Machine K) (O : Origin K l r) (k : ℕ) (p : Flag.Return K n l) :=
  ∀ x, O.dIn x → JTrace C k p ((Shape.dIn C n l).repr x)

theorem Wide.mono {p : Skin.Call K n r l} (h : Wide C O k p) (hk : k ≤ j) :
    Wide C O j p := fun x hx => (h x hx).mono hk

theorem Dense.mono {p : Flag.Call K n l} (h : Dense C O k p) (hk : k ≤ j) :
    Dense C O j p := fun x hx => (h x hx).mono hk

theorem SendWide.mono {p : Skin.Return K n r l} (h : SendWide C O k p) (hk : k ≤ j) :
    SendWide C O j p := fun x hx => (h x hx).mono hk

theorem SendDense.mono {p : Flag.Return K n l} (h : SendDense C O k p) (hk : k ≤ j) :
    SendDense C O j p := fun x hx => (h x hx).mono hk

end WLMI.ThreadBits

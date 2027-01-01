import WLMI.ThreadBits.Mixed
import WLMI.ThreadBits.Growing
import WLMI.Generator.StageEntry

/-! # Connecting the generator certificates to the menu used in an actual call -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.Epilogue

def CatalogBound (F : Design.Factory) (d a b j : ℕ) {K : Type} [Field K] [DecidableEq K]
    (C : Machine K) {l : ℕ} (s : Weave.Good K l) :=
  ∀ {m n w t q P : ℕ} (hp : 0 < P) (hl : 0 < l) (e : F.Qualified t d P m n w q hl),
    m ≤ a → n ≤ a → w ≤ a → t ≤ a → q ≤ a → P ≤ a → F.N t ≤ a →
      Mixed.Ready C s b j (F.productLeft hp hl e) ∧
      Mixed.Ready C s b j (F.productRight hp hl e)

def Sourced (R : Resources) :=
  ∃ (F : Design.Factory) (d : ℕ) (a : ℕ → ℕ), Poly a ∧
    ∀ {r n i : ℕ}, Domain r n → Dummy.size r n ≤ i → 1 ≤ i →
      ∀ {K : Type} [Field K] [DecidableEq K] (C : Machine K)
        (s : Weave.Good K (Epilogue.width R.N n)) (b j : ℕ),
        CatalogBound F d (a i) b j C s → Mixed.Stock C s b j (Setup.stock R n)

end WLMI.ThreadBits

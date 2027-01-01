import WLMI.SetupHeight.Prepared
import WLMI.ThreadBits.OfferSource

/-! # The compiler emits the same products for which the height bounds were proved -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace WLMI.Setup
open LV WLMI.Uniform Epilogue

/-- The selected compiler has a uniform source of both orientations of the thin products. -/
theorem prepared_sourced :
    ∃ (C d D k : ℕ) (p : Compiler),
      (∀ r n : ℕ, (p.run (r,n)).2 ≤ work k r n ∧
        Implements (p.run (r,n)).1 r n
          (budget C d (max 1 n) (max 1 r)) (D * max 1 n * (max 1 r)^3)) ∧
      SmallSetup p ∧ (∃ M e : ℕ, ∀ r n, SetupPeak p r n (M * (1+r+n)^e)) ∧
      ∃ R, Routed p R ∧ ThreadBits.Sourced R := by
  obtain ⟨R,e,t⟩ := ThreadBits.equipped_source
  obtain ⟨C,d,D,k,p,h,s,g,v⟩ := prepared_for e
  exact ⟨C,d,D,k,p,h,s,g,R,v,t⟩

end WLMI.Setup

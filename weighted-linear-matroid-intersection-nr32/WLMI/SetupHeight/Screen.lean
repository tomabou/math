import WLMI.SetupHeight.Verdict
import WLMI.SetupHeight.Objectives

/-! # An arbitrary candidate, including rejection and timeout under its own alarm -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace WLMI.Setup
open Twin History WeightBits LV WLMI.Uniform WLMI.Flag Border
variable {r n u v k t : ℕ} {Z : Type} {E : Gauss.Rect ℚ r r u}
  {P : MM.Product ℚ r (Dummy.size r n) r v}

theorem safe_screen (hr : 0 < r) (z : Full ℚ r n) (l : Link Z Z)
    (s : Source Z) (p : Jet ℚ (Full ℚ r n × Z) (SignedPrice (Dummy.size r n)))
    (hs : Tapes l s s)
    (hp : Joint (base (@Eq ℚ)) (pair (inputLink ℚ r _) l) (signRel _) p p)
    (hd : ReviewSites k E P z.1) (hf : ReviewSites k E P z.2.1)
    (h : ∀ a : Z, Limited k t p (.prod (inputValue z) (l.repr a))) :
    SafeShape k (Twin.code (screen E P hr s p t)) (inputValue z) := by
  apply safe_shared
  intro ξ
  obtain ⟨a,he⟩ := loaded hs ξ
  rw [he,← input_repr]
  refine safe_guarded hp (z,a) _ ?_ (fun y => verdict_sites hr z l a y hd hf)
  change Limited k _ _ (.prod ((inputLink ℚ r _).repr z) (l.repr a))
  rw [input_repr]
  exact h a

end WLMI.Setup

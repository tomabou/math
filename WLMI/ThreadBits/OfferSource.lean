import WLMI.ThreadBits.OfferCatalog

/-! # A jointly constructible and height-certified source of thin products -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace WLMI.ThreadBits
open WLMI.Epilogue WLMI.Flag.Tiers Filter

theorem equipped_source : ∃ R : Resources, Setup.Equipped R ∧ Sourced R := by
  obtain ⟨R⟩ := resources
  obtain ⟨F⟩ := Design.factory
  obtain ⟨d,T,e⟩ := F.scaling
  obtain ⟨B,h⟩ := F.overhead_poly d T
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let floor := 1+T+N
  let R' : Resources := ⟨R.f,R.w,R.m,R.q,B,floor,
    fun J h _ hl => Setup.Offer.stock F e (by unfold floor at h; omega)
      (by unfold floor at h; omega) hl (hN J (by unfold floor at h; omega))⟩
  have hj (n : ℕ) : 1 ≤ scaleLog floor n := by unfold scaleLog floor; omega
  have ht (n : ℕ) : T ≤ scaleLog floor n := by unfold scaleLog floor; omega
  have hl (n : ℕ) : 2*scaleLog floor n ≤ Epilogue.width floor n := by
    unfold Epilogue.width samples
    omega
  have hf (n : ℕ) := hN (scaleLog floor n) (by unfold scaleLog floor; omega)
  refine ⟨R',?_,F,d,Offers.bound F d T floor,Offers.bound_poly F d T floor,?_⟩
  · intro C n
    exact Setup.Offer.grants F e C (fun i => scaleLog floor (n i))
      (fun i => Epilogue.width floor (n i)) (fun i => hj (n i)) (fun i => ht (n i))
      (fun i => hl (n i)) (fun i => hf (n i))
  · intro r n i H hi _ K _ _ C s b j hc
    exact Offers.stock e (hj n) (ht n) (hl n) (hf n) (Offers.power_le floor H hi) s hc

end WLMI.ThreadBits

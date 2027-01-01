import FastLDMI.Global.Raw.Journal

/-! # Erasure retains all gauges, scalar costs and answers -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Raw
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {q : Bank m i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {G : MM.Kernels}

open TS2.Recursive (PairTable Logging)
variable {p : Bank (rows i) i K} {A : First.M i K} {b : Fin i → ℤ}
    {s : Logger.Bundle i K}


theorem certify (e : Logger.Saved p A b s) :
    state (engine p) (cache p v) (Complete A) b s.1 := by
  obtain ⟨mask,clr,B,_,g,d,_⟩ := e
  exact ⟨⟨mask,B,g,⟨⟨⟨d.normal.stored,d.normal.valid⟩,d.normal.positive,d.normal.reduced⟩,
    d.done,d.marks,d.minimum⟩⟩,clr⟩

def Saved (p : Bank (rows i) i K) (A : First.M i K) (b : Fin i → ℤ) (y : Bundle i K) :=
  ∃ s, Logger.Saved p A b s ∧ erase s = y

set_option maxHeartbeats 350000 in
theorem law_report (w : Covered p v k) (a : Logger.cond p f) (alt : Alt A) (z : First.isolated A)
    (h : Logger.Unique A) :
    DigitLaw (report p) A (Scaling.Driver.reset p.n) (Saved p A) (Logger.per p v k f) := by
  have x := (licensed (Logger.board w)).digits (Logger.room i) a A alt h.some z
  have y := Logger.law w a alt z h
  have old := original (Logger.legal p) (engine p)
  have now := mounts (Logger.room i) p
  have d := ((Logger.board w).det.functional (Logger.board w).engine (Logger.room i)).deterministic
  constructor
  · intro b sgn
    obtain ⟨r,_,q,e,_⟩ := x.initial b sgn
    obtain ⟨s,u,t,⟨j,l,b₀,t₀⟩,m⟩ := y.initial b sgn
    obtain ⟨e₁,e₂⟩ := d.1 (old.first e) l
    change r = s.1 at e₁
    subst r
    subst q
    exact ⟨erase s,⟨s,u,rfl⟩,t,⟨j,now.first e,b₀,t₀⟩,m⟩
  intro b c a₀ prev step
  obtain ⟨v,prev,rfl⟩ := prev
  obtain ⟨r,_,q,e,_⟩ := x.carry b c v.1 (certify prev) step
  obtain ⟨s,u,t,⟨j,l,b₀,t₀⟩,m⟩ := y.carry b c v prev step
  obtain ⟨e₁,e₂⟩ := d.2 (old.next e) l
  change r = s.1 at e₁
  subst r
  subst q
  exact ⟨erase s,⟨s,u,rfl⟩,t,⟨j,now.next e,b₀,t₀⟩,m⟩

end
end FastLDMI.Global.Raw

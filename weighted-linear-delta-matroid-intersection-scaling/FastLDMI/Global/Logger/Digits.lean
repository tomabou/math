import FastLDMI.Global.Logger.Length

/-! # The weighted call emits no more than one item per actual digit -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Logger
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  TS2.Recursive
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a : ℝ} {G : MM.Kernels}


open Numeric.Entry.StorageOps

variable {x y : EntryValue i K} {z : Result i K} {s : Bundle i K} {l : List (PairTable i K)}
    {A : First.M i K} {B : ChartMat i K} {b c : Fin i → ℤ} {γ : ℕ}


open Scaling.Driver

theorem history_length (w : Covered p v k) (c : Fin i → Int)
    (hc : ∀ i, (c i).natAbs ≤ sourceBound p.n N)
    (run : Scaling.Driver.solve (routines p) (A,p.n,c) s n) :
    s.2.length ≤ horizon p.n N := by
  obtain ⟨T,_,_,⟨S,_,_,⟨r,_,_,⟨u,_,_,a,b,_⟩,x,_⟩,e,_⟩,⟨rfl,_⟩,_⟩ := run
  have d := deterministic w
  obtain ⟨_,v,_⟩ := prep_run A c w.pos
  obtain ⟨rfl,_⟩ := (prepScript (routines p)).deterministic d v a
  have fits : ∀ i, Fits (amplified p.n c i) (Scaling.Driver.power (horizon p.n N)) :=
    fun i => fits_horizon (amplified_bound (hc i))
  obtain ⟨k,hk,_,_,g,_⟩ := place_run A (Scaling.Driver.reset p.n) (amplified p.n c) fits
  obtain ⟨rfl,_⟩ := (placeScript (routines p)).deterministic d g b
  have l := startLength x
  have q : S.1.2.1 = Scaling.Driver.power k := by rw [x.choose_spec.choose_spec.2.1]
  have h := length e k q
  change T.2.2.length ≤ _
  omega

theorem digits (w : Covered p v k) (a : cond p f) (alt : Alt A) (z : First.isolated A)
    (h : Unique A) (c : Fin i → Int)
    (hc : ∀ i, (c i).natAbs ≤ sourceBound p.n N) :
    ∃ s, Saved p A (amplified p.n c) s ∧ s.2.length ≤ horizon p.n N ∧
      Task.Under (Scaling.Driver.solve (routines p)) (A,p.n,c) s
        ((horizon p.n N+1) * (per p v k f+1024*p.n)) := by
  have hi : i ≤ p.n := by simpa using w.dim.pairs
  obtain ⟨s,y,u,r,t⟩ := pass (law w a alt z h) w.pos hi c hc
  exact ⟨s,y,history_length w c hc r,_,r,t⟩

end
end FastLDMI.Global.Logger

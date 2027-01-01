import FastLDMI.Global.Logger.Sign

/-! # The carry appends the measured basis on the same path -/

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


set_option maxHeartbeats 250000 in
theorem carry (w : Covered p v k) (a : cond p f) (h : Unique A)
    (j : Saved p A b s) (step : Follows b c) :
    ∃ r, Saved p A c r ∧ Task.Under (routines p).next
      (incoming A (Scaling.Driver.reset p.n) c,s) r (per p v k f) := by
  obtain ⟨B,r⟩ := finish_state h j
  have mask := j.1
  obtain ⟨P,⟨q,read,le⟩,rep⟩ := (board w).forest r.digit r.ready
  have canopy : P.ExitTable (Scaling.support s.1.1)
      (Canopy.twice b (fun j => (((engine p).face s.1.2).marks j).z)) (Complete A) := by
    rw [mask,← r.valid]
    exact rep.table r.digit.normal.valid r.digit.done
  let t := (incoming A (Scaling.Driver.reset p.n) c,s.1)
  let z := refineInput t P
  have cert : (Carry.result z).Cert (Complete A)
      (marked c (fun _ => Scaling.Driver.reset p.n)) ((engine p).previous b s.1.2) := by
    have e := canopy.digit r.digit.marks step
    dsimp only at e
    rw [mask] at e
    have l := e.rename (forCarry (rows i) i)
    unfold Carry.result Carry.support
    change (P.restore (Scaling.support s.1.1) _ |>.rename _).Cert _ _ _
    rw [mask]
    exact l
  obtain ⟨x,⟨k',store,u⟩,loaded,g⟩ := (board w).prepare cert h.some
  have start : x.raw.seed = (Carry.result z).mat := by rw [store.1];rfl
  have past : History A (Carry.result z).mat ((dump p s.1.2.raw).val :: s.2) :=
    .step r.past r.reached (dump_link w r.reached.alt r.ordinary read) r.mask _
  have size : i ≤ (engine p).n := by simpa using w.dim.pairs
  have cmp := loaded.reset.refine size r.digit (r.valid.trans loaded.family.symm) step g
  obtain ⟨o,d,g'⟩ := complete w a past start loaded cmp
  have t' : Task.Under ((legal p).entries (room i)).carry t
      ⟨(Carry.result z).tree,x⟩ (cost p.n (installCost p.n) (extractCost p.n)) := by
    refine ⟨_,.run read store,?_⟩
    have lim := Carry.time K w.pos w.dim.terms z
    rw [cost_eq]
    simp only [carryClock,mountClock,Clock.fields]
    unfold z at lim
    omega
  have l : Task.Under (codes p).next t o (fixed p v k f) := t'.seq g'
  obtain ⟨n,q,u⟩ := l
  have a' := dump_time w r.reached.alt r.ordinary
  exact ⟨(_, _),d,⟨_,⟨n,q,rfl,rfl⟩,by simp only [per,nextClock];omega⟩⟩

theorem law (w : Covered p v k) (a : cond p f) (alt : Alt A) (z : First.isolated A)
    (h : Unique A) :
    DigitLaw (routines p) A (Scaling.Driver.reset p.n) (Saved p A) (per p v k f) :=
  ⟨sign w a alt z h,fun _ _ _ => carry w a h⟩

end
end FastLDMI.Global.Logger

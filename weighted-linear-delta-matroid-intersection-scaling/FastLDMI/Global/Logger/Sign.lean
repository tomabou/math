import FastLDMI.Global.Logger.Code

/-! # The first digit initializes an empty history -/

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


theorem sign (w : Covered p v k) (a : cond p f) (alt : Alt A) (z : First.isolated A)
    (h : Unique A) (b : Fin i → ℤ) (b₀ : ∀ j, b j = -1 ∨ b j = 0) :
    ∃ s, Saved p A b s ∧ Task.Under (routines p).first
      (incoming A (Scaling.Driver.reset p.n) b) s (per p v k f) := by
  let t := incoming A (Scaling.Driver.reset p.n) b
  have size : Fintype.card (Fin (2*i)) ≤ p.n := by
    rw [Fintype.card_fin]
    have f : width (rows i) i ≤ p.n := w.dim.terms
    unfold width at f
    omega
  have cert : (First.result (room i) t).Cert (Complete A)
      (marked b (fun _ => Scaling.Driver.reset p.n)) (Engine.firstFloor p.n) :=
    (Sign.cert alt z (⟨0,room i⟩ : Fin (rows i)) b₀ size).rename (forSign (rows i) i)
  obtain ⟨x,⟨d,store,u⟩,loaded,g⟩ := (board w).prepare cert h.some
  have start : x.raw.seed = (First.result (room i) t).mat := by rw [store.1];rfl
  obtain ⟨s,j,c⟩ := complete w a (History.start (room i) _ _) start loaded
    (loaded.reset.initial loaded.good b₀ g)
  have r : Task.Under ((legal p).entries (room i)).first t
      ⟨(First.result (room i) t).tree,x⟩ (cost p.n (installCost p.n) (extractCost p.n)) := by
    refine ⟨_,.run store,?_⟩
    have le := First.time K (room i) w.pos w.dim.terms t
    rw [cost_eq];simp only [mountClock,Clock.fields];omega
  have l : Task.Under (codes p).first t s (fixed p v k f) := r.seq c
  obtain ⟨n,q,u⟩ := l
  exact ⟨(s,[]),j,⟨_,⟨n,q,rfl,rfl⟩,by simp only [firstClock,per,nextClock,Clock.fields];omega⟩⟩

end
end FastLDMI.Global.Logger

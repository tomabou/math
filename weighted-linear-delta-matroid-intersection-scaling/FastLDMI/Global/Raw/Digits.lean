import FastLDMI.Global.Raw.History

/-! # One linked-list entry per refinement -/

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

open Scaling.Driver

abbrev Step (i : ℕ) (K : Type) := Scaling.Driver.Stage (First.M i K) (Bundle i K) i

theorem startLength {S : Step i K} {n} {j} (b : Scaling.Driver.boot (report p) j S n) :
    S.2.2.length = 0 := by
  obtain ⟨y,t,⟨z,a,b,_,⟨_,_,g,_⟩,_⟩,rfl,_⟩ := b
  change y.2.length = 0
  rw [g]; rfl

theorem nextLength {S T : Step i K} {n} (a : advance (report p) S T n) :
    T.2.2.length = S.2.2.length+1 ∧ T.1.2.1 = S.1.2.1 / 2 := by
  obtain ⟨v,_,_,⟨z,_,_,⟨rfl,_⟩,⟨y,_,⟨_,_,_,⟨rfl,_⟩,⟨_,_,g,_⟩,_⟩,rfl,_⟩,_⟩,⟨rfl,_⟩,_⟩ := a
  exact ⟨(congrArg List.length g).trans (List.length_cons ..),rfl⟩

theorem length {S T : Step i K} {n} (a : digitLoop (report p) S T n) (k : ℕ)
    (u : S.1.2.1 = Scaling.Driver.power k) :
    T.2.2.length ≤ S.2.2.length+k := by
  unfold digitLoop at a
  induction a generalizing k with
  | stop => exact Nat.le_add_right ..
  | @step s y t _ _ e a _ ih =>
    obtain ⟨p,n⟩ := nextLength a
    cases k with
    | zero => simp [refining,u] at e
    | succ k =>
      have q := ih k (by rw [n,u,power_half])
      omega


variable {r : Bundle i K}

theorem history_length (w : Covered p v k) (c : Fin i → Int)
    (hc : ∀ i, (c i).natAbs ≤ sourceBound p.n N)
    (run : Scaling.Driver.solve (report p) (A,p.n,c) r n) :
    r.2.length ≤ horizon p.n N := by
  obtain ⟨T,_,_,⟨S,_,_,⟨r,_,_,⟨u,_,_,a,b,_⟩,x,_⟩,e,_⟩,⟨rfl,_⟩,_⟩ := run
  have d := report_det w
  obtain ⟨_,v,_⟩ := prep_run A c w.pos
  obtain ⟨rfl,_⟩ := (prepScript (report p)).deterministic d v a
  have fits : ∀ i, Fits (amplified p.n c i) (Scaling.Driver.power (horizon p.n N)) :=
    fun i => fits_horizon (amplified_bound (hc i))
  obtain ⟨k,hk,_,_,g,_⟩ := place_run A (Scaling.Driver.reset p.n) (amplified p.n c) fits
  obtain ⟨rfl,_⟩ := (placeScript (report p)).deterministic d g b
  have l := startLength x
  have q : S.1.2.1 = Scaling.Driver.power k := by rw [x.choose_spec.choose_spec.2.1]
  have h := length e k q
  change T.2.2.length ≤ _
  omega

theorem digits (w : Covered p v k) (a : Logger.cond p f) (alt : Alt A) (z : First.isolated A)
    (h : Logger.Unique A) (c : Fin i → Int)
    (hc : ∀ i, (c i).natAbs ≤ sourceBound p.n N) :
    ∃ r, Saved p A (amplified p.n c) r ∧ r.2.length ≤ horizon p.n N ∧
      Task.Under (Scaling.Driver.solve (report p)) (A,p.n,c) r
        ((horizon p.n N+1) * (Logger.per p v k f+1024*p.n)) := by
  have hi : i ≤ p.n := by simpa using w.dim.pairs
  obtain ⟨o,y,u,r,t⟩ := pass (law_report w a alt z h) w.pos hi c hc
  exact ⟨o,y,history_length w c hc r,_,r,t⟩

end
end FastLDMI.Global.Raw

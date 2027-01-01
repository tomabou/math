import FastLDMI.Audit.FiniteCargo.Fits

/-! Leaf keys are one and two. Each plan at a fork is sized by an actual list of distinct selected vertices, with a singleton fallback. -/

namespace FastLDMI.FiniteCargo
open LDMI Global Global.Slate Pulse
noncomputable section

variable {V W K : Type} {L : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K]
variable [Fintype V] [Fintype W] [DecidableEq K]

variable (v : Axis V) (ω : Axis W) (d : Depot.Grid V W)
  (u : 2 < L) (w : v.len < L)
include u w

theorem plan_bound (C : Finset V) (h : V) (x : Arbor.Bed V K) (φ : V → K) (l : ℤ) :
    (Slate.start v ω d C h x φ l).val.n < L := by
  have z := Slate.span_length v (collected v C).1.1
  simp only [Slate.start,bind_val,ref_val]
  generalize (Pulse.collect v C).val = a at z ⊢
  cases a with
  | nil => exact show 1 < L by omega
  | cons i a => exact z.trans_lt w

theorem route_fits (t : ℕ) (C : Finset V) (h : V) (q : V → ℤ) (x : Arbor.Twig V K) :
    Fits L (Manual.route v ω d t C h q x).val := by
  induction x generalizing t C h q with
  | point =>
    rw [Manual.route,bind_val,Manual.stamp_val]
    exact fits_nil.cons _ (show 1 < L by omega) (fun p e => nomatch e)
  | pair =>
    rw [Manual.route]
    simp only [bind_val,Manual.stamp_val]
    exact fits_nil.cons _ u (fun p e => nomatch e)
  | fork l φ x a ih =>
    rw [Manual.route]
    simp only [bind_val,ref_val,Manual.crown,Manual.stamp_val]
    have n := plan_bound v ω d u w C h x φ l
    apply Fits.cons _ _ n
    · intro p e
      exact Option.some.inj e ▸ n
    exact scan_fits _ _ _ _ _ (fun i D => ih i _ D i x.q)

theorem execute_fits (C : Finset V) (X : Arbor.Store V K) :
    Fits L (Manual.execute v ω d C X).val := by
  simp only [Manual.execute,bind_val,ref_val]
  exact scan_fits _ _ _ _ _ (fun i D => route_fits v ω d u w 0 D i _ _)

end
end FastLDMI.FiniteCargo

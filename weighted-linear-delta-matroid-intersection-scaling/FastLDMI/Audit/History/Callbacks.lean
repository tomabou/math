import FastLDMI.Audit.History.Limits

/-! # History assertions on the actual callback graph -/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code
  Global Tier.Install Tier.Service Tier.Tail

set_option synthInstance.maxSize 1500

variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {p : Global.Bank m i K} {v : Vouchers} {k : Global.Prices}
    {b c : Fin i → ℤ} {P : Entry.Canopy (Fin m) (Fin i) K}
    {y : Dual.Result m i (Global.Slot m i K)}
    {h : 0 < m} {W t : ℕ}
open Scaling.Driver
variable {A : Dual.Instance i K}

/-- The reference optimizer's routines with their dual annotations. -/
abbrev annotated (h : 0 < m) (p : Global.Bank m i K) (A : Dual.Instance i K) (W : ℕ) :=
  Dual.annotated h (engine p) (programs h p) A W

abbrev ordinary (h : 0 < m) (p : Global.Bank m i K) :=
  ((programs h p).entries h).program (engine p)

/-- Strengthen just the physical forest read in each warm start. -/
def linked (h : 0 < m) (p : Global.Bank m i K) (A : Dual.Instance i K) (W : ℕ) :
    Routines (Dual.Instance i K) (Dual.Result m i (Global.Slot m i K)) i where
  first := (annotated h p A W).first
  next arg out t :=
    ∃ c, arg.1 = incoming A (Scaling.Driver.reset p.n) c ∧
    Dual.rangeBound c ≤ Shield.width p.n W ∧
    ∃ x a r P j, (programs h p).CarryRun arg x a ∧
      (programs h p).forest arg.2.2.raw P j ∧
      Observed p W arg.2 P ∧
      (∀ R, debt (store arg.2) ≤ R → Estimate p.n W R (Dual.carryLimits p.n c P)) ∧
      Dual.Post (Dual.carryLimits p.n c P) (engine p) (programs h p) x out r ∧ t = a+r+1

theorem erase :
    Dual.Included (optimize (linked h p A W)) (optimize (ordinary h p)) := by
  apply Dual.extend
  · exact ⟨fun e => Dual.raw_first (W:=W) e⟩
  constructor
  rintro arg out t ⟨c,u,b,x,a,r,P,j,g,y,_,_,d,z⟩
  exact Dual.raw_next (A:=A) (W:=W) ⟨c,u,b,x,a,r,P,j,g,y,d,z⟩

abbrev StageAt (m i : ℕ) (K : Type) :=
  Stage (Dual.Instance i K) (Dual.Result m i (Global.Slot m i K)) i

variable {x z : StageAt m i K}

theorem refine (bank : Covered p v k) (size : 2*i+2 ≤ m)
    (state : Dual.Correct (engine p) (Global.cache p v) A x)
    (bound : Shield.Bounded p.n W x.1)
    (act : advance (annotated h p A W) x z t) :
    advance (linked h p A W) x z t := by
  have width : Dual.rangeBound (heads x.1.2.2) ≤ Shield.width p.n W :=
    Finset.sup_le (fun i _ => bound.digit i)
  rcases act with ⟨a,_,_,⟨u,_,_,⟨rfl,rfl⟩,⟨out,_,⟨arg,_,q,⟨rfl,rfl⟩,go,rfl⟩,rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩
  obtain ⟨c,eq,b,y,a,r,P,j,g,read,d,z⟩ := go
  have s := observe bank size width state.2.2 (h:=h) read
  have dim : i ≤ p.n := by simpa using bank.dim.pairs
  have e (R : ℕ) (u : debt (store x.2) ≤ R) := s.estimate dim u b
  exact ⟨_,_,_,⟨_,_,_,⟨rfl,rfl⟩,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,
      ⟨c,eq,b,y,a,r,P,j,g,read,s,e,d,z⟩,rfl⟩,rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩

end FastLDMI.Audit.History

import FastLDMI.Audit.History.Progress

/-! # A page annotates exactly one execution of a scaling callback -/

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

open Signed CallTree
variable {A : Dual.Instance i K} {R N : ℕ}
    {x : ChartNode m i (Global.Slot m i K)}
open Scaling.Driver

def tagged (h : 0 < m) (A : Dual.Instance i K) (j : Page p) :
    Routines (Dual.Instance i K) (Dual.Result m i (Global.Slot m i K)) i where
  first arg out t :=
    ∃ b, arg = incoming A (Scaling.Driver.reset p.n) b ∧
    ∃ x a r, (programs h p).FirstRun h arg x a ∧
      Issued j h (Dual.signLimits p.n) x out r ∧ t = a+r+1
  next arg out t :=
    ∃ c, arg.1 = incoming A (Scaling.Driver.reset p.n) c ∧
    ∃ x a r P u, (programs h p).CarryRun arg x a ∧
      (programs h p).forest arg.2.2.raw P u ∧
      Issued j h (Dual.carryLimits p.n c P) x out r ∧ t = a+r+1

theorem untag (j : Page p) :
    Dual.Included (tagged h A j).first (ordinary h p).first ∧
    Dual.Included (tagged h A j).next (ordinary h p).next := by
  constructor
  · constructor
    rintro arg out t ⟨_,_,x,a,r,entry,link,clock⟩
    exact ⟨x,a,r,entry,(issue_iff.mpr ⟨j,link⟩).run h,clock⟩
  constructor
  rintro arg out t ⟨_,_,x,a,r,_,_,entry,_,link,clock⟩
  exact ⟨x,a,r,entry,(issue_iff.mpr ⟨j,link⟩).run h,clock⟩

theorem estimate_sign (pos : 0 < N) (W R : ℕ) :
    Estimate N W R (Dual.signLimits N) := by
  have s := (Shield.split_width (W:=W) pos).2
  have f : (Dual.signLimits N).unit ≤ (feeCap N W : ℤ) := by
    unfold Dual.Limits.unit feeCap Dual.chargeLimit
    simp only [Dual.Limits.rounds,Dual.signLimits]
    omega
  have u : (Dual.signLimits N).dual ≤ restored N W R := by
    change 2*(1+Scaling.base (quota N)) ≤ _
    unfold restored roofBound feeCap Dual.chargeLimit
    omega
  have g : (Dual.signLimits N).mass ≤ ((N * feeCap N W : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left f (by omega)
  have e : (Dual.signLimits N).length = 0 := rfl
  have w : (Dual.signLimits N).top ≤ (priceBound N W R : ℤ) := by
    unfold priceBound Dual.Limits.top
    omega
  exact ⟨f,by omega,u,w,by unfold Dual.Limits.step shiftBound; omega⟩

theorem first {arg : Arg (Dual.Instance i K) i}
    (pos : 0 < p.n) (go : (linked h p A W).first arg y t) :
    ∃ j : Page p, (tagged h A j).first arg y t ∧ j.last = y.2 ∧ Admitted W 0 j := by
  obtain ⟨b,rfl,sgn,x,a,r,entry,post,clock⟩ := go
  obtain ⟨j,d⟩ := issue_iff.mp post
  refine ⟨j,⟨b,rfl,x,a,r,entry,d,clock⟩,d.2.2.1,?_,?_⟩
  · rw [d.1]
    exact fun _ _ => estimate_sign pos _ _
  rw [d.2.1]
  exact History.mono (sign_mount pos sgn entry W) (by unfold amount; omega)

theorem later {arg : Arg (Dual.Instance i K) i × Dual.Result m i (Global.Slot m i K)}
    (go : (linked h p A W).next arg y t) :
    ∃ j : Page p, (tagged h A j).next arg y t ∧ j.last = y.2 ∧
      Admitted W (debt (store arg.2)) j := by
  rcases arg with ⟨arg,z⟩
  obtain ⟨c,e,b,x,a,r,P,u,g,read,_,est,post,clock⟩ := go
  change arg = _ at e
  subst arg
  obtain ⟨j,d⟩ := issue_iff.mp post
  refine ⟨j,⟨c,rfl,x,a,r,P,u,g,read,d,clock⟩,d.2.2.1,?_,?_⟩
  · rw [d.1]; exact est
  rw [d.2.1]
  exact carry_mount g read (est _ le_rfl) b

end FastLDMI.Audit.History

import FastLDMI.Audit.History.Loop

/-! # End-to-end price histories at the original time -/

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
variable {A : Dual.Instance i K} {u z : StageAt m i K}
    {a : Arg (Dual.Instance i K) i} {j : Page p} {l : List (Page p)}
variable {answer : Fin i → Bool}

/-- Keep each digit transcript in order. The input preparation,
place determination, numerical routines, projections, tests and clocks
are exactly the original ones. -/
def Recorded (h : 0 < m) (p : Global.Bank m i K)
    (A : Dual.Instance i K) (l : List (Page p)) : Task (Arg (Dual.Instance i K) i) (Fin i → Bool) :=
  fun a y t => ∃ j s, l = j::s ∧
    Task.seq (Task.seq (Task.seq (Dual.startTask (tagged h A j))
      (fun u z d => HistoryLoop h p A u z d s))
      (finishCode _ _ _).run) (extract _ _).run a y t

theorem Recorded.erase (r : Recorded h p A l a answer t) :
    optimize (ordinary h p) a answer t := by
  obtain ⟨j,s,_,out,g,d,⟨z,e,f,⟨u,b,w,a,steps,rfl⟩,finish,rfl⟩,last,rfl⟩ := r
  exact ⟨out,_,_,⟨z,_,_,⟨u,_,_,release_start.map a,steps.erase,rfl⟩,finish,rfl⟩,last,rfl⟩

/-- A single range at every page, including all physical command
boundaries. It depends on n, W, and one statistic of the physical log. -/
noncomputable def ceiling (p : Global.Bank m i K) (W : ℕ) (l : List (Page p)) :=
  limit p.n W (horizon p.n W + 1) 0 (displacement l)

structure Checked (p : Global.Bank m i K) (W : ℕ) (l : List (Page p)) : Prop where
  length : l.length ≤ horizon p.n W + 1
  history : FollowsPages W 0 l
  bound : ∀ j ∈ l, Holds W (ceiling p W l) j

theorem record (pos : 0 < p.n) (hc : ∀ j, (c j).natAbs ≤ sourceBound p.n W)
    (run : optimize (linked h p A W) (A,p.n,c) answer t) :
    ∃ l, Recorded h p A l (A,p.n,c) answer t ∧ Checked p W l := by
  obtain ⟨out,q,d,solve,last,rfl⟩ := run
  obtain ⟨z,_,_,⟨u,_,_,boot,r,rfl⟩,finish,rfl⟩ :=
    (Shield.exact_run pos hc).mp solve
  obtain ⟨k,b,_,place,_⟩ := Shield.booted pos hc boot
  obtain ⟨j,start,e,mount⟩ := initial pos boot
  obtain ⟨l,steps,n,tail⟩ := collect r k place
  have fit : (j::l).length ≤ horizon p.n W + 1 := by simpa [n] using b
  have seq : FollowsPages W 0 (j::l) := .step mount (by rw [e]; exact tail)
  refine ⟨j::l,⟨j,l,rfl,out,_,d,⟨z,_,_,⟨u,_,_,start,steps,rfl⟩,
    finish,rfl⟩,last,rfl⟩,fit,seq,bounded seq ?_⟩
  unfold ceiling limit
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (base_le p.n) fit)

variable {f : ℕ}
    (bank : Covered p v k) (size : 2*i+2 ≤ m)
    (rate : Rate (engine p).data.M (engine p).Q p.scale f)
    (alt : Alt A) (ok : ∃ d, Complete A d) (iso : First.isolated A)
    (hc : ∀ j, (c j).natAbs ≤ sourceBound p.n W)

include bank size rate alt ok iso hc in
theorem exact_history :
    optimize (ordinary h p) (A,p.n,c) answer t ↔
      ∃ l, Recorded h p A l (A,p.n,c) answer t ∧ Checked p W l :=
  ⟨fun run => record bank.pos hc ((replay bank size rate alt ok iso hc _ _).mp run),
    fun ⟨_,r,_⟩ => r.erase⟩

end FastLDMI.Audit.History

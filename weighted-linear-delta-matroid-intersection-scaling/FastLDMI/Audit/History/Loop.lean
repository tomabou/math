import FastLDMI.Audit.History.Tagged

/-! # One page for every actual halving -/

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

inductive HistoryLoop (h : 0 < m) (p : Global.Bank m i K) (A : Dual.Instance i K) :
    StageAt m i K → StageAt m i K → ℕ → List (Page p) → Prop where
  | stop (u : StageAt m i K) (done : refining u = false) :
      HistoryLoop h p A u u ((refiningCode _ _ _).time u + 1) []
  | step {u v z k t j l} (go : refining u = true) (run : advance (tagged h A j) u v k)
      (tail : HistoryLoop h p A v z t l) :
      HistoryLoop h p A u z ((refiningCode _ _ _).time u + 1 + k + t) (j::l)

theorem initial (pos : 0 < p.n)
    (run : Dual.startTask (linked h p A W) a u t) :
    ∃ j : Page p, Dual.startTask (tagged h A j) a u t ∧
      j.last = u.2.2 ∧ Admitted W 0 j := by
  obtain ⟨r,d,_,start,⟨out,s,⟨arg,a,t,z,go,rfl⟩,rfl,rfl⟩,rfl⟩ := run
  obtain ⟨j,hit,e,w⟩ := first pos go
  exact ⟨j,⟨r,d,_,start,⟨out,_,⟨arg,a,t,z,hit,rfl⟩,rfl,rfl⟩,rfl⟩,e,w⟩

theorem subsequent (run : advance (linked h p A W) u z t) :
    ∃ j : Page p, advance (tagged h A j) u z t ∧
      j.last = z.2.2 ∧ Admitted W (debt (store u.2)) j := by
  rcases run with ⟨a,_,_,⟨v,_,_,⟨rfl,rfl⟩,⟨out,_,⟨arg,_,q,⟨rfl,rfl⟩,go,rfl⟩,rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩
  obtain ⟨j,hit,e,w⟩ := later go
  refine ⟨j,?_,e,w⟩
  exact ⟨_,_,_,⟨_,_,_,⟨rfl,rfl⟩,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,hit,rfl⟩,rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩

theorem collect (r : Shield.Chain p.n W c (linked h p A W) u z t)
    (d : ℕ) (place : u.1.2.1 = Scaling.Driver.power d) :
    ∃ l, HistoryLoop h p A u z t l ∧ l.length = d ∧ FollowsPages W (debt (store u.2)) l := by
  induction r generalizing d with
  | stop u _ _ done =>
    refine ⟨[],.stop u done,?_,.nil _⟩
    cases d with
    | zero => rfl
    | succ d =>
      simp only [refining,place,power_next,decide_eq_false_iff_not] at done
      have := power_pos d
      omega
  | @step u v z k t _ _ go run half _ ih =>
    cases d with
    | zero => simp [refining,place] at go
    | succ d =>
      rw [power_next] at place
      obtain ⟨l,e,n,w⟩ := ih d (by omega)
      obtain ⟨j,p,a,b⟩ := subsequent run
      refine ⟨j::l,.step go p e,by simp [n],.step b ?_⟩
      rw [a]
      exact w

theorem release_start :
    Dual.Included (Dual.startTask (tagged h A j)) (Dual.startTask (ordinary h p)) := by
  apply Dual.Included.seq (Dual.Included.refl _)
  exact (Dual.Included.seq (Dual.Included.refl _) (untag j).1).save

theorem release_step :
    Dual.Included (advance (tagged h A j)) (advance (ordinary h p)) := by
  apply Dual.Included.seq _ (Dual.Included.refl _)
  apply Dual.Included.seq (Dual.Included.refl _)
  exact (Dual.Included.seq (Dual.Included.refl _) (untag j).2).save

theorem HistoryLoop.erase (r : HistoryLoop h p A u z t l) :
    digitLoop (ordinary h p) u z t := by
  induction r with
  | stop u done => exact .stop u done
  | step go run _ ih => exact .step go (release_step.map run) ih

end FastLDMI.Audit.History

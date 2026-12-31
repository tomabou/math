import Rank2.OnlineThin.Restore

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J]
    {h : ℕ} [Field K] [DecidableEq K] {g : Gauge K} {M : Matrix I J K}
    {S U : Finset J} {q : Pool I J} {r : ℕ} {v : ℕ}
    {R : (Answer I J) K → Prop}

noncomputable def scan (q : Pool I J) :
    List (Finset J) → Finset J → Solve I J
  | [], S => last q S
  | U::l, S => reduce q S U (scan q l)

theorem scan_runs (hm : Small g h M)
    (hq : Solves q n w H) (hn : 0 < n) (hi : Fintype.card I ≤ n)
    {l : List (Finset J)} (hl : ∀ U ∈ l, U.card ≤ n) {S D : Finset J}
    (hs : S.card ≤ n) (hc : Covers M S D) (hall : D ∪ total l = Finset.univ) :
    Runs g (scan q l S) M (fun z => Pivot M z.1 z.2)
      (l.length*reduceW n w + (panelW n w + Fintype.card J * (16*n))) (panelH n h H) := by
  induction l generalizing S D with
  | nil =>
    have hd : D = Finset.univ := by simpa [Thin.total] using hall
    subst D
    simpa only [scan,List.length_nil,zero_mul,zero_add] using last_runs hm hq hn hi hs hc
  | cons U l ih =>
    have hu : U.card ≤ n := hl U (by simp)
    rw [scan,List.length_cons,Nat.succ_mul]
    refine (reduce_runs hm hq hn hi hs hu
      (v := l.length*reduceW n w+(panelW n w+Fintype.card J*(16*n)))
      (b := panelH n h H) ?_).weaken (by omega) (by omega)
    intro E hh hc'
    exact ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)) hh (hc.next hc')
      (by rw [Finset.union_assoc];exact hall)

variable [Listing I] [Listing J]

@[noinline, nospecialize] def scanEC (C : UniformMM.Config) (n : ℕ)
    (hi : Listing.fee I ≤ 64) (hj : Listing.fee J ≤ 64)
    (l : List (Finset J)) (S : Finset J) :
    EC (scan (pool C n I J) l S) basisCost 1024 :=
  descendList (P:=fun l => ∀ s : Finset J, EC (scan (pool C n I J) l s) basisCost 1024)
    (fun _ s => lastEC C n s hi hj)
    (fun t l ih s => (reduceEC (k:=scan (pool C n I J) l)
      C n s t (fun u => ih () u) hi).up (by decide)) l S

end Rank2.OnlineThin


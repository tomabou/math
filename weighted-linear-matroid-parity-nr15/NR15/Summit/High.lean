import NR15.Summit.Rates

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Summit

open NR53 NR15.Digit NR15.Root NR15.Control Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}
variable {S X : Type} {I : Type} {s x s' : S} {U : I → Stage F} {J : I → S}
  {a : Machine F S X} {d : Plan}
namespace Work
variable (w : Work a d)

namespace Wired
variable {w} (r : Wired w)
include r

theorem pay (v : ∀ i, Good a (U i) (J i)) :
    Paced F (fun i => w.pack (U i) (J i)) (fun i => w.pack (U i) (w.next (U i) (J i)))
      (fun i => w.due (U i) (J i)) (fun i => (U i).limit w.limit) := by
  refine Paced.cap (Q:=fun i => a.limit (U i)) ?_ (fun i => (w.same (U i)).le)
  refine Paced.split (fun i => w.due_one (v i))
    ((r.test U J v).grow 16 (fun i => w.due_test (v i))) ?_ ?_
  · exact r.paid_active (fun i => v i.val) (fun i => i.property)
  · exact Paced.input.congr (fun i => by rw [(w.idle_at _ _ i.property).1])

omit r in
def pilot (y : Wired w) : Pilot F S (ℕ × X) where
  scale := d
  limit := w.limit
  encode := w.pack
  snap := a.read
  first := w.first
  next := w.next
  go := w.go
  due := w.due
  grant := w.grant
  ok := Good a
  start t := (w.begins t).1
  stay _ _ h := w.remain h
  done t s _ k := ⟨(w.idle_at t s k).1,(w.idle_at t s k).2.le⟩
  pos t s h := div_nonneg (w.hold t s h.1) (by norm_num)
  one _ _ h := w.due_one h
  open₀ t := (w.begins t).2.1
  grow _ _ h g _ _ u := (w.progress h g u).2
  openPaid := y.paid_open
  advancePaid _ _ := y.pay

def finalState (r : Wired w) (t : Stage F) := r.pilot.stop t

theorem cost_bound :
    Paced F Stage.input (fun t => w.pack t (r.finalState t))
      (fun t => t.bill d.exponent (d.degree+1)) (fun t => t.limit w.limit) :=
  r.pilot.execute

theorem reached (t : Stage F) :
    Good a t (r.finalState t) ∧ (a.read t (r.finalState t)).live.card ≤ w.cap t := by
  refine ⟨r.pilot.at_point t _,le_of_not_gt fun h => ?_⟩
  exact (r.pilot.out t).2.1 (decide_eq_true h)
end Wired

end Work
end NR15.Summit

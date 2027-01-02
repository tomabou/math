import NR15.Summit.High
import NR15.Boot.Reduce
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

open NR15.Flag NR15.Tier.Study

structure Exit (F : Type) [Field F] [DecidableEq F] (σ : ℝ) where
  last : Stage F → Digit.Frame F
  small : ℕ
  degree : ℕ
  delay : ℕ
  paid : Paced F Stage.input (fun t => Digit.bare (last t))
    (fun t => t.bill σ degree) (fun t => t.limit delay)
  state : ∀ t : Stage F, Station.Trimmed t (last t) (span t)
  short : ∀ t : Stage F, (t.read (last t)).live.card ≤ small*radius t
  past : ∀ t : Stage F, ∃ c, Snapshot.Prefix t.array.matrix t.charge t.first (t.read (last t)) c
  done : ∀ t : Stage F, Clear t (t.read (last t))

structure Link (w : Work a d) where
  wired : w.Wired
  bound : ℕ
  stop : ∀ t : Stage F, w.cap t ≤ bound*radius t
  frame : Stage F → S → Digit.Frame F
  read : ∀ (t : Stage F) (s : S), Good a t s → t.read (frame t s) = a.read t s
  trimmed : ∀ (t : Stage F) (s : S), Good a t s → Station.Trimmed t (frame t s) (span t)
  exportPaid :
    Paced F (fun t => w.pack t (wired.finalState t))
      (fun t => Digit.bare (frame t (wired.finalState t))) d.up (fun t => t.limit w.limit)

namespace Link
variable {w : Work a d}
def exit (v : Link w) : Exit F d.exponent where
  last t := v.frame t (v.wired.finalState t)
  small := v.bound
  degree := d.degree+1
  delay := w.limit
  paid := v.wired.cost_bound.seq (v.exportPaid.grow d.coeff d.display)
  state t := v.trimmed _ _ (v.wired.reached t).1
  short t := by
    rw [v.read _ _ (v.wired.reached t).1]
    exact (v.wired.reached t).2.trans (v.stop t)
  past t := by
    rw [v.read _ _ (v.wired.reached t).1]
    obtain ⟨c,_,q⟩ := (v.wired.reached t).1.2.2
    exact ⟨c,q.path⟩
  done t := by
    rw [v.read _ _ (v.wired.reached t).1]
    exact (v.wired.reached t).1.2.1
end Link


end NR15.Summit

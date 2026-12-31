import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Overwrite
import Rank2.OnlineBatch.Calibrate

/-! Repivot a small group. Size information needed by the numerical
solver comes from the measured index map. -/
set_option autoImplicit false
namespace Rank2.Online
open Large Listing
variable {A B C : Wire} {α : Type} {a b : ℕ}

theorem Toll.route {p : Flow A B α} {f : α → Code B C} (hp : Toll p a)
    (hf : ∀ i, AtLeast (f i) b) : AtLeast (p.route f) (a+b) := by
  intro K _ _ h x
  have ht := hp h x (W:=A) x (fun i => Code.seq .snd (f i)) (t:=b) (fun i y => by
    simpa only [Code.run,Run.bind_work,Run.pure,Nat.zero_add] using hf i h y)
  simpa only [Flow.route,Code.run,Run.bind,Run.pure,Nat.zero_add] using ht

namespace Batch
variable {m N w H D c : ℕ} {G : Finset (Fin m)} {u : Scheme N w H D}

@[macro_inline] def SchemeEC.changePanelRaw (f : SchemeEC u) (t : Atlas G)
    (S : Finset (Line G.card)) (hc : 2*limit m+20 ≤ c := by decide) :
    EC (u.changePanel t.logical S) c 128 := by
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  have hfee : fee (Line G.card)=3 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  let e := (f.calibrate (c:=c) S EC.arg (by omega)).finish
  let z := EC.pair EC.arg (EC.seq (t.block (by omega)) e)
  let r := t.panel (c:=c) (by omega)
  rw [Scheme.changePanel]
  rw [← keyed_eq t.count t.exact_size] at r ⊢
  exact (z.seq r).mono le_rfl (by omega)

set_option maxHeartbeats 195000 in
@[noinline, nospecialize] def SchemeEC.changePanelExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (t : Atlas G)
    (S : Finset (Line G.card)) (hc : 2*limit m+20 ≤ c)
    (height : K → ℕ) (data : Storage (Mat (Line m) (Line m)) K) :=
  (SchemeEC.changePanelRaw f t S hc).run height data

@[noinline, nospecialize] def SchemeEC.changePanelJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (t : Atlas G)
    (S : Finset (Line G.card)) (hc : 2*limit m+20 ≤ c) :
    EC (guarded.spec.scheme.changePanel t.logical S) c 128 :=
  { run := fun height data => SchemeEC.changePanelExec guarded f t S hc height data
    ok := (SchemeEC.changePanelRaw f t S hc).ok
    same := (SchemeEC.changePanelRaw f t S hc).same }

@[macro_inline] def SchemeEC.changePanel (f : SchemeEC u) (t : Atlas G)
    (S : Finset (Line G.card)) (hc : 2*limit m+20 ≤ c := by decide) :
    EC (u.changePanel t.logical S) c 128 :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (g.scheme.changePanel t.logical S) c 128)
    (fun g f => SchemeEC.changePanelJob g f t S hc)
    (Kernel.mk u) f

@[macro_inline] def SchemeEC.repivot (f : SchemeEC u) (G : Finset (Fin m))
    (hc : 2*limit m+28 ≤ c := by decide) : EC (u.repivot G) c 168 := by
  rw [Scheme.repivot]
  refine EC.mono (a:=20+(1+1+6+1+1+2+1+(1+128+1)+1)+1) ?_ le_rfl (by omega)
  let e := (atlas (A:=Scheme.Serve m) (c:=c-6) G (by omega)).mono
    (show c-6+6 ≤ c by omega) le_rfl
  refine EF'.route e ?_
  intro t
  exact EF'.route (f:=fun F => .seq .fst (u.changePanel t.logical F)) ((t.select (c:=c) (by omega)).runOn EC.snd) (fun F =>
    EC.seq EC.fst (f.changePanel (c:=c) t F (by omega)))

theorem SchemeEC.repivot_price (f : SchemeEC u) (G : Finset (Fin m)) :
    AtLeast (u.repivot G) 1 := by
  rw [Scheme.repivot]
  refine Toll.route (a:=0) (b:=1) (Toll.weaken (index_price G) (Nat.zero_le _)) ?_
  intro t
  refine Toll.route (a:=0) (b:=1) (@Toll.runOn _ _ _ _ 0 0 _ _ ?_ (AtLeast.none _)) ?_
  · exact Toll.weaken (Toll.map (Toll.gather _ _) _) (Nat.zero_le _)
  intro F
  refine AtLeast.seq (m:=0) (n:=1) (AtLeast.none _) ?_
  unfold Scheme.changePanel
  refine AtLeast.seq (m:=1) (n:=0) ?_ (AtLeast.none _)
  refine AtLeast.pair (m:=0) (n:=1) (AtLeast.none _) ?_
  refine AtLeast.seq (m:=0) (n:=1) (AtLeast.none _) ?_
  exact Toll.finish (f.calibrate_positive _ _)

end Batch
end Rank2.Online

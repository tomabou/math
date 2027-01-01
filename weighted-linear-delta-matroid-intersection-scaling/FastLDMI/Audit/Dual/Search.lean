import FastLDMI.Audit.Dual.State

/-!
# Every attainable interval prefix has bounded marks

The marked search and the optional cache preparation must be counted in
the same observation period. This avoids charging the quota again at
each internal stage.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

variable {b : I → ℤ} {j : Bill} {h : Report} {raw : X} {p : ℕ} [DecidableEq I]

def Since (l : Limits) (b : I → ℤ) (s : Snapshot (Fin t) I) : Prop :=
  ∀ {u q}, Snapshot.Interval b s u q → Band l l.rounds u

theorem Since.start {k : ℕ} {base : Snapshot (Fin t) I}
    (marks : Band l k base) (room : k+1 ≤ l.rounds)
    (fresh : ∀ i, (base.marks i).seen = none)
    (part : Snapshot.Interval b base (E.snap x) j) : Since l b (E.snap x) :=
  fun tail => (marks.after fresh (part.trans tail)).mono room

theorem Since.current {s : Snapshot (Fin t) I} (h : Since l b s) :
    Band l l.rounds s := h (.empty _)

theorem Since.trans {s u : Snapshot (Fin t) I} (p : Since l b s)
    (e : Snapshot.Interval b s u j) : Since l b u := fun q => p (e.trans q)

variable [Fintype I] [Field K] {A : Mat (Axes (Fin t) I) K}

variable {C : Dynamic.Cache t m X} {rate fee : ℕ}
    (ops : E.Access A b C rate fee)

include ops

theorem raw_safe (g : E.Normal x A b) (active : C.active z x) (cap : C.height x ≤ E.peak)
    (safe : Safe l (E.snap x)) (call : E.call x (searchRequest z) raw p)
    (receipt : E.Receipt b z x ⟨x.tree,raw⟩ j h) :
    Safe l (E.snap ⟨x.tree,raw⟩) := by
  by_cases high : z.high = true
  · exact safe.marked (receipt.batch high)
  obtain ⟨u,a,r,_,op,_⟩ := ops.consume g active cap (Bool.eq_false_iff.mpr high)
  rw [searchRequest,if_neg high] at call
  obtain ⟨rfl,rfl⟩ := ops.det r call
  exact safe.consume op

theorem search (s : E.Dimensions) (budget : DataBound l b) (cur : E.Current A b w x)
    (active : C.active w.zone x) (cap : C.height x ≤ E.peak)
    (safe : Safe l (E.snap x)) (since : Since l b (E.snap x))
    (run : E.Search w.zone x y a) :
    E.Normal y A b ∧ Frame l E y ∧ Since l b (E.snap y) ∧
      C.active w.zone y ∧ C.height y ≤ E.peak ∧ ∃ j h, E.Receipt b w.zone x y j h := by
  obtain ⟨u,p,j,h,call,ok,rec,on,le,_⟩ :=
    ops.raw_search s cur.normal active cap cur.flags
      (fun top => cur.inside.2.2.resolve_left (by simp [top]))
  have step := raw_safe ops cur.normal active cap safe call rec
  obtain ⟨v,k,al,n,f,norm,on',le',_⟩ := ops.active_align ok on (by omega)
  obtain ⟨rfl,rfl⟩ := run.unique ops.det (.go call al)
  have out := rec.align f norm
  have e : E.snap y = E.snap ⟨x.tree,u⟩ := by
    rw [snap,snap,f]
    exact Face.snap_eq norm.kept.equiv
  refine ⟨n,frame budget n.toGood ?_ (since out.events),since.trans out.events,
    on',le'.trans (le.trans cap),j,h,out⟩
  rw [e]
  exact step

end FastLDMI.Audit.Dual

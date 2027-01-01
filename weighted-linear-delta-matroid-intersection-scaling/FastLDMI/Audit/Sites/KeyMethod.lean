import FastLDMI.Audit.Sites.Direct
import FastLDMI.Audit.Sites.KeyDune

/-!
Two costed continuations of the physical solver. On the large branch
the channel references are retained in the list read by `printAll`.
The list of `blocks` in its interface denotes that same list with the
dictionary fields forgotten. These lemmas also identify the exact
`Pulse.call` event at each branch.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
noncomputable section

variable {U : Type} [DecidableEq U] [Fintype V] [DecidableEq K]
    {C : Crag.Context U V K} {p : V} {X : Card V K} {r : List V}
    {q : V → V} {Q : V → ℤ} {z : Audit.Sparse.Buffer V}
    {Y : Crag.Folio U V K} {w : Axis U}

def serveSmall (d : Axis V) (C : Crag.Context U V K) (q : V → V)
    (X : Card V K) (o : Extended.Reply V K) (m : ℕ) := do
  let _ ← Pulse.ref X.pivot
  let y ← Pulse.join C.dummy C.mate
  let t ← Pulse.join X y
  let v ← Pulse.join C.form t
  let _ ← Pulse.join q v
  let a ← Pulse.invoke ⟨o,m⟩
  let b ← Pulse.ref a.api
  let n ← Pulse.ref b.width
  Brook.install U d C.dummy C.mate X.label.site a n

def serveLarge (w : Axis U) (d : Axis V) (C : Crag.Context U V K) (p : V)
    (X : Card V K) (W : List (Channel V K)) (cells : V → Bool)
    (o : Many.Extended.Reply V K) (m : ℕ) := do
  let H ← (do
    let x ← Pulse.invoke ⟨(W,cells,o),m⟩
    let N ← Pulse.fst x
    let t ← Pulse.snd x
    let a ← Pulse.snd t
    Quay.printAll d X.label.site C.form p C.dummy C.mate C.arms (blocks (bundles N)) a)
  Lagoon.install w d C.project C.blank C.pivot p H

omit [DecidableEq U] in
theorem callSmall {o : Extended.Reply V K} (e : Ready d X.keys.rows) (v : Direct X.keys)
    (q₀ : PlantKeys z q C.form k C.dummy (bits C.dummy) C.mate X.label (.keyed X.keys) o m) :
    Brook.compute U d (TJ.Extended.machine d k) (TJ.Extended.serves d k).det
      q C.form X.label.site C.dummy C.mate = serveSmall d C q X o m := by
  have y := (single_keys z (A:=X.label) e v.1.shows (bit_spec C.dummy)).mpr q₀
  have h := call_eq (p:=TJ.Extended.machine d k) (x:=(q,C.form,X.label.site,C.dummy,C.mate))
    (TJ.Extended.serves d k).det (Brook.empty X.pivot K) y
  simp only [Card.label,Label.site] at h
  apply pulse_eq <;>
    simp only [Brook.compute,serveSmall,Pulse.bind_val,Pulse.bind_time,Pulse.ref_val,
      Pulse.join,Pulse.ref_time,Card.label,Label.site] <;>
    rw [h]

theorem callLarge {W : List (Channel V K)} {cells : V → Bool} {xs : List V}
    {o : Many.Extended.Reply V K}
    (q₀ : BeginKeys z d k C.arms r C.hub q C.form X.label.site p C.star C.dummy C.mate
      W cells xs o m) (w : Axis U) :
    Lagoon.compute w d C.project C.blank C.pivot k (Many.Extended.machine d k)
      (Many.Extended.serves d k).det C.hub q C.form X.label.site p C.star C.dummy C.mate
      C.arms r = serveLarge w d C p X W cells o m := by
  have h : Dune.Begin d k (Many.Extended.machine d k)
      (C.arms,r,C.hub,q,C.form,X.label.site,p,C.star,C.dummy,C.mate)
      (blocks (bundles W),xs.toFinset,o) m := by
    cases q₀.exact.1 with
    | run x y t =>
      obtain ⟨i,e,g⟩ := draft_drop x
      exact .run (.run i (forest_drop e y).1) ((many_iff g).mpr t)
  have g := call_eq (p:=Dune.Begin d k (Many.Extended.machine d k))
    (x:=(C.arms,r,C.hub,q,C.form,X.label.site,p,C.star,C.dummy,C.mate))
    (Dune.det (w:=Many.Extended.machine d k) d k (Many.Extended.serves d k).det)
    ([],∅,Dune.empty V K) h
  apply pulse_eq <;>
    simp only [Lagoon.compute,Quay.assemble,Dune.plant,g,serveLarge,Pulse.bind_val,Pulse.bind_time,
      Pulse.fst,Pulse.snd,Pulse.invoke]

end
end FastLDMI.Audit.Sites

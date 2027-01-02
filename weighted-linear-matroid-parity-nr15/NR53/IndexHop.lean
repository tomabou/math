import NR53.TrustJoin
import NR53.IndexHistory
import NR53.IndexRow
import NR53.IndexStep
import NR53.ThinWalk

/-! Recover the single-layer record from the top of every pile. A gate has two axes and an empty history. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover Front Phys
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p : ℕ} {x y : Cabinet F}
  {M : Finset (Fin n)} {s π : Fin n → ℤ} {i j : Fin n} {h : ℕ} {X : Set (Fin n)}
  {A : Tagged F (Fin n) (Fin p)}
  {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n} {k : H}
  {Q : H → Tagged F (Fin n) (Fin p)} {α : Fin n → Fin p → Prop}
  {I : Type*} {T : I → ℝ}
namespace IndexStack
variable {d : IndexStack F}

section
open Sample
variable (t : Portals R x P f m)

section

include t

theorem dummy (e : k ∉ others R f) : ¬R.Broad k := by
  have u : f (R.hub k) := by_contra e
  intro l
  obtain ⟨i,j,a,b,g,h,r⟩ := l.two
  have z (i) (y : R.ofAxis i = k) (v : i ≠ R.hub k) : i = m (R.hub k) :=
    (t.alternatives u ((R.own k).trans y.symm)).resolve_left v
  exact r ((z i a g).trans (z j b h).symm)

theorem layers (pos : 0 < d.1)
    (b : Badged α (memory d (small n x.1.1.1.1.1.2) (Front.paint n x.1.1)) R (Front.paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) (others R f) Q) :
    ∃ Y, RecordedLayers R x.1.1 f Q (active d x) Y ∧
      ∀ k ∈ others R f, ∀ {E : Finset (Sample (Fin n))} (q : Model (small n x.1.1.1.1.1.2) E),
        Inside (small n x.1.1.1.1.1.2) E (Packing.point R (side (small n x.1.1.1.1.1.2)) k) (Y k) →
        Entry q (Packing.point R (side (small n x.1.1.1.1.1.2)) k) (Y k) (Q k) (R.hub k) (evalAt n x.1.1.1.2) (Front.paint n x.1.1)
          ((active d x).2.1 (R.hub k).val) d.2.2 (used d) := by
  have l (k) : ∃ Y : Finset (Sample (Fin n)),
      Past (small n x.1.1.1.1.1.2) (Packing.point R (side (small n x.1.1.1.1.1.2)) k) Y ∧
      (Packing.point R (side (small n x.1.1.1.1.1.2)) k ∈ Y ↔ R.Broad k) ∧
      (k ∈ others R f → ∀ {E : Finset (Sample (Fin n))} (q : Model (small n x.1.1.1.1.1.2) E),
        Inside (small n x.1.1.1.1.1.2) E (Packing.point R (side (small n x.1.1.1.1.1.2)) k) Y →
        Entry q (Packing.point R (side (small n x.1.1.1.1.1.2)) k) Y (Q k) (R.hub k) (evalAt n x.1.1.1.2) (Front.paint n x.1.1)
          ((active d x).2.1 (R.hub k).val) d.2.2 (used d)) := by
    by_cases e : k ∈ others R f
    · obtain ⟨Y,h,r,v⟩ := (b k e).item
      rw [node_eq] at h r v
      rw [wide_eq] at r
      rw [active_here t.stack.root.data.length]
      exact ⟨Y,h,r,fun _ => v⟩
    exact ⟨∅,atom _ _,iff_of_false (notMem_empty _) (dummy t e),fun h => (e h).elim⟩
  choose Y h u r using l
  exact ⟨Y,⟨⟨h,u⟩,pos,fun q y => ⟨fun k e => r k e q (y k e)⟩⟩,r⟩

theorem directory (pos : 0 < d.1)
    (a : Loaded R (Front.paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) (fun i => forget (Q i)))
    (b : Badged α (memory d (small n x.1.1.1.1.1.2) (Front.paint n x.1.1)) R (Front.paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) (others R f) Q) :
    DirectoryAt (startHubs R x.1.1) x.1.1 f Q (active d x) := by
  obtain ⟨Y,c,_⟩ := layers t pos b
  obtain ⟨q,e⟩ := c.entries
  exact ⟨⟨Y,q,⟨e.valid⟩⟩,fun i => (a i).real paint_odd⟩

end

/-! The fresh pointer at a pushed head has the expected address, actual price and the certified decoder for all future containing models. -/
section

include t

variable (w : Look R x P) (sl : Front.sparse R x.1.1.1.1)
  (inj : Function.Injective R.tip) (pos : 0 < d.1)
  (lim : n ≤ 4*(massOf (small n x.1.1.1.1.1.2)+p+1)) (nam : p ≤ n)
  (a : Loaded R (Front.paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) (fun i => forget (Q i)))
  (b : Badged α (memory d (small n x.1.1.1.1.1.2) (Front.paint n x.1.1)) R (Front.paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) (others R f) Q)
include sl inj pos lim nam a b

set_option maxHeartbeats 2000000 in
theorem built {j : w.guide.Heads} (e : j ∈ others w.parts f)
    (l : w.guide.stage.level j.val = 2) (r : ¬Save.Fused w.guide j) :
    memory (record d x) (small n x.1.1.1.1.1.2) (Front.paint n x.1.1) w.price j.val (w.stored j.val).2.1
      {i | w.guide.toHead i = j} (w.guide.stated D.form Q j) := by
  obtain ⟨Y,h,hk⟩ := layers t pos b
  have g : RecordedLayers R (singleVisit x) f Q (active d x) Y :=
    ⟨⟨h.hist.past,h.hist.broad⟩,h.positive,h.data⟩
  have c := w.cut.next_log sl t.stack.clean g.hist
  have u : (w.stored j.val).2.1 = (x.2 j.val.val).2.1+1 := by
    rw [Look.stored,Save.record,w.guide.held,ite_eq_right r,Save.update,ite_eq_left l]
    rfl
  have p' : w.price = evalAt n (later (singleVisit x)).1.2 := by
    rw [w.cut.price,w.clip_time];rfl
  unfold memory
  rw [u,saved t.stack.root.data.length,p']
  have ne : node (small n x.1.1.1.1.1.2) j.val {i | w.guide.toHead i = j} = Packing.point w.parts (side (small n x.1.1.1.1.1.2)) j :=
    node_eq (R:=w.parts) (k:=j)
  have eq : wide j.val {i | w.guide.toHead i = j} ↔ w.parts.Broad j := wide_eq (R:=w.parts)
  refine ⟨w.cut.logAfter Y j,?_,?_,?_⟩
  · exact (ne.symm ▸ (show Sample.Past (small n x.1.1.1.1.1.2) (Packing.point w.parts (side (small n x.1.1.1.1.1.2)) j) _ from c.past j))
  · rw [ne,eq];exact c.broad j
  intro E q v
  rw [ne] at v ⊢
  have f' (k) (u : k ∈ w.cut.block j) := w.free_before t e (w.cut.owner_iff.mpr u)
  apply w.cut.local_entry (Q:=Q) (l:=active d x) (a:=j) (q:=q) (Y:=Y)
    (a.shape paint_odd) t.stack.clean sl inj (fun k h => (b _ (f' k h)).empty)
    g.hist pos lim nam _ ((w.guide.hot _).mp l) v
  constructor
  intro k u
  have c := w.cut.child_scope sl t.stack.clean g.hist u v
  exact (hk k (f' k u) q c).keep (composeAt d x).keep Set.Subset.rfl

end

end

/-! Carry the decoder across both a price motion and the simultaneous release of old branches. Nonempty page ranges and per-axis stack depths are part of the invariant. -/
structure Kept (α : Fin n → Fin p → Prop) (x : Cabinet F) (f : Fin n → Prop) (d : IndexStack F) :
    Prop where
  positive : 0 < d.1
  thin : LeanAt n x
  size : n ≤ 4*(massOf (small n x.1.1.1.1.1.2) + p + 1)
  count : p ≤ n
  slots : Readable α (memory d (small n x.1.1.1.1.1.2) (Front.paint n x.1.1)) x f

theorem Kept.hop (r : Kept α x f d) (t : Portals R x P f m) (w : Look R x P)
    (inj : Function.Injective R.tip) :
    Kept α (hopBack x) f (record d x) := by
  have s : Front.sparse R x.1.1.1.1 := ((neat t.stack.root.data).mp r.thin).slim
  obtain ⟨Q,a,b⟩ := r.slots.full t.stack
  refine ⟨(composeAt d x).pos r.positive,r.thin.hop w,r.size,r.count,?_⟩
  exact w.forward t a (carried t.stack.root.data.length b) (flexible (d:=record d x))
    (fun _ e l h => built t w s inj r.positive r.size r.count a b e l h)

theorem Kept.walk (r : Kept α x f d) (t : Portals R x P f m) (inj : Function.Injective R.tip)
    (j : Walk R x P y) (l : ℕ) (done : leftTime (tick^[l] x) = 0) :
    Kept α y f (step^[l] (x,d)).2 := by
  induction j generalizing d l with
  | @stop U H v j D R x P a e =>
    have v : step (x,d) = (x,d) := Prod.ext (ite_eq_left e) (ite_eq_left e)
    rw [Function.iterate_fixed v]
    exact r
  | @step U H v D R x u P w _ ih =>
    let : Fintype H := Fintype.ofSurjective R.ofAxis (fun i => ⟨_,R.own i⟩)
    cases l with
    | zero => exact (w.positive.ne' done).elim
    | succ l =>
      have e : step (x,d) = (hopBack x,record d x) := Prod.ext w.step (ite_eq_right w.positive.ne')
      rw [Function.iterate_succ_apply,w.step] at done
      rw [Function.iterate_succ_apply,e]
      exact ih (r.hop t w inj) (t.advance w) Subtype.val_injective l done

theorem Kept.complete (r : Kept α x f d) (t : Portals R x P f m) (inj : Function.Injective R.tip) :
    Kept α (conclude x) f (run (x,d)).2 :=
  r.walk t inj (Front.walk t.stack) _ (Front.walk t.stack).finished.1

end IndexStack

end NR53.Packing

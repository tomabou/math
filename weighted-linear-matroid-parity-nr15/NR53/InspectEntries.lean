import NR53.BindTravel
import NR53.BindUpdate
import NR53.InspectLogNext
import NR53.HistoryAppend
import NR53.HistoryLower
import NR53.BindDormant
import NR53.BindFull

/-! Link the raw directory to an actual inspection. Each requirement on a formation follows from this step of the deterministic scan and the incoming invariant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] [Fintype H] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {i j : Fin n} {y : Drive F}
namespace Inspection
variable (w : Inspection R y) {a : w.guide.Heads} {k : H}

section

include w
open Packing
open scoped Classical
variable {M : Finset (Fin n)} {γ : Fin n → Bool}
  {Y : H → Finset (Sample (Fin n))}
open Packing.Sample
variable {E : Finset (Sample (Fin n))}

open Packing.JourneyData Wedge Wedge.Recover
variable {p : ℕ} {Q : H → Tagged F (Fin n) (Fin p)}
  {f : Fin n → Prop} {m : Fin n → Fin n} {l : Ledger F} {bits : H → Set (Fin p)}
  {pay : Fin p → ℤ} {q : Model (small n y.1.1.1.2) E}

theorem surveyed (a : w.guide.Heads) (l : Ledger F) :
    Survey.Matches (compose y l).1 R (w.block a) a.val (side (small n y.1.1.1.2))
      (fun k => (l.2.1 (R.hub k).val).head.1) := by
  apply w.from_arrays
  intro i
  rw [JourneyData.present,w.root.data.length,tab_in _ _ i.isLt]

theorem surveyed_lit (a : w.guide.Heads) (l : Ledger F) :
    Survey.Matches (compose y l).1 (startHubs R y) (w.block a) a.val
      (side (small n y.1.1.1.2)) (fun k => (l.2.1 (R.hub k).val).head.1) :=
  let d := w.surveyed a l
  ⟨d.shape,d.len,d.le,d.old_at,d.new_at,d.color,d.alive⟩

theorem address (a : w.guide.Heads) (l : Ledger F) :
    modeKey (small n y.1.1.1.2) R (side (small n y.1.1.1.2)) (w.block a) a.val (fun j => l.2.1 (R.hub j).val)
      ((compose y l).1.keyAt (compose y l).1.hits a.val.val) :=
  w.key_good (w.surveyed a l) (fun _ => decide_eq_true_iff)

end

/-! Recognition of the two update cases by local counters and the pivot reuse lemma. -/
section

include w
open Packing
open scoped Classical
variable {M : Finset (Fin n)} {γ : Fin n → Bool}
  {Y : H → Finset (Sample (Fin n))}
open Packing.Sample
variable {E : Finset (Sample (Fin n))}

open Packing.JourneyData Wedge Wedge.Recover
variable {p : ℕ} {Q : H → Tagged F (Fin n) (Fin p)}
  {f : Fin n → Prop} {m : Fin n → Fin n} {l : Ledger F} {bits : H → Set (Fin p)}
  {pay : Fin p → ℤ} {q : Model (small n y.1.1.1.2) E}
variable (c : Formed q R (w.block a) (side (small n y.1.1.1.2)) a.val Q (evalAt n y.1.2) (paint n y) Y
    (fun j => l.2.1 (R.hub j).val) (compose y l).pages (takenPages l))
include c

theorem stays_class (s : (compose y l).1.stays (a.val.val) = true) :
    c.Same (R.ofAxis a.val) ∧ R.hub (R.ofAxis a.val) = a.val := by
  obtain ⟨e,u,b⟩ := (Bind.touched (x:=(compose y l)) (w.surveyed a l) (w.self a)
    (M:=(small n y.1.1.1.2)) (fun _ => decide_eq_true_iff)).mp s
  exact ⟨⟨w.self a,(c.valid _ (w.self _)).bit.mp u,Prod.ext b (congrArg (side (small n y.1.1.1.2)) e)⟩,e⟩

theorem starts_class (d : Traced R y Y) (sl : Front.sparse R y.1.1)
    (cl : R.NoInside D.B) (t : w.res.full (R.ofAxis a.val)) (s : (compose y l).1.stays (a.val.val) ≠ true) : c.start := by
  intro j h e v
  have p := w.one_color_pin sl cl t w.side_ix (M:=(small n y.1.1.1.2))
    (fun _ => decide_eq_true_iff) h ((d.broad _).mp e) v
  have g : j = (R.ofAxis a.val) := (R.own j).symm.trans (congrArg R.ofAxis p.symm)
  apply s
  apply (Bind.touched (x:=(compose y l)) (w.surveyed a l) (w.self a)
    (M:=(small n y.1.1.1.2)) (fun _ => decide_eq_true_iff)).mpr
  rw [← g]
  exact ⟨p.symm,(c.valid _ h).bit.mpr e,congrArg Prod.fst v⟩

end

/-! The actual directory branch agrees with the broad-part predicate. For every formed part the previous entries suffice to start the local proof. -/
section

include w
open Packing
open scoped Classical
variable {M : Finset (Fin n)} {γ : Fin n → Bool}
  {Y : H → Finset (Sample (Fin n))}
open Packing.Sample
variable {E : Finset (Sample (Fin n))}

open Packing.JourneyData Wedge Wedge.Recover
variable {p : ℕ} {Q : H → Tagged F (Fin n) (Fin p)}
  {f : Fin n → Prop} {m : Fin n → Fin n} {l : Ledger F} {bits : H → Set (Fin p)}
  {pay : Fin p → ℤ} {q : Model (small n y.1.1.1.2) E}
variable (d : Traced R y Y)
  (r : Entries q R (w.block a) (side (small n y.1.1.1.2)) Q (evalAt n y.1.2) (paint n y) Y
    (fun j => l.2.1 (R.hub j).val) (compose y l).pages (takenPages l))
include r

include d in
theorem detected : (compose y l).bigger (a.val.val) = true ↔ w.parts.Broad a := by
  rw [Bind.bigger,Bind.at_source (x:=(compose y l)) (w.surveyed a l)]
  exact w.broad_test (w.surveyed a l) ((r.valid _ (w.self _)).bit.trans (d.broad _))

include d in
theorem assembled (sl : Front.sparse R y.1.1) (cl : R.NoInside D.B)
    (t : w.res.full (R.ofAxis a.val)) (u : w.parts.Broad a)
    (v : Inside (small n y.1.1.1.2) E (Packing.point w.parts (side (small n y.1.1.1.2)) a) (w.logAfter Y a)) :
    Formed q R (w.block a) (side (small n y.1.1.1.2)) a.val Q (evalAt n y.1.2) (paint n y) Y
      (fun j => l.2.1 (R.hub j).val) (compose y l).pages (takenPages l) := by
  rw [w.formed_point,logAfter,ite_eq_left t,ite_eq_left u] at v
  exact ⟨r,w.positive_rows sl u,fun _ => decide_eq_true_iff,
    fun _ => w.log_le sl cl d t,v⟩

end

end Inspection

end NR53.Front

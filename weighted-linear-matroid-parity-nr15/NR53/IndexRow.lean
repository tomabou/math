import NR53.InspectEntries

/-! Assemble a fresh row from the actual children. This uses the local starred forms and does not require a flat history for unrelated parts. -/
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

theorem clear_lit (cl : R.NoInside D.B) :
    (startHubs R y).NoInside (trimmed D y.1.2).B := by
  intro i j e
  rw [trim_at,cl _ _ e,ite_self]

theorem forming (sh : Skew.Hubs.Shape R (evalAt n y.1.2) (paint n y) (fun i => forget (Q i)))
    (t : w.res.full (R.ofAxis a.val)) :
    Realizes (evalAt n (later y).1.2) (paint n y)
      (forget (mount w.guide.unitResolution (R.ofAxis a.val) a.val
        (w.guide.normLine (R.ofAxis a.val)) (matrixForm D.form) Q))
      (stars F a.val {i | R.ofAxis i ∈ w.block a}) := by
  have e : {i | R.ofAxis i ∈ w.block a} = {i | w.guide.toHead i = a} := Set.ext fun _ => w.joins.symm
  have v : Skew.Hubs.Shape (startHubs R y) (evalAt n y.1.2) (paint n y) (fun i => forget (Q i)) :=
    ⟨sh.real,sh.place⟩
  rw [e,w.price,forget_mount]
  exact w.guide.born_real a D.form v t paint_odd w.pos w.root.priced w.root.one_color

set_option maxHeartbeats 800000 in
theorem local_row (sh : Skew.Hubs.Shape R (evalAt n y.1.2) (paint n y) (fun i => forget (Q i)))
    (cl : R.NoInside D.B)
    (sl : Front.sparse R y.1.1) (inj : Function.Injective R.tip)
    (h : ∀ k ∈ w.block a, Q k ∅ 0 0 1 1)
    (t : w.res.full (R.ofAxis a.val)) (l : Ledger F) :
    RowStep w.guide.unitResolution (R.ofAxis a.val) a.val (side (small n y.1.1.1.2)) Q (evalAt n y.1.2)
      (evalAt n (later y).1.2) (paint n y) ((compose y l).cards (a.val.val))
      (litData y).2.2.1 (compose y l).coeff (matrixForm D.form)
      (w.guide.normLine (R.ofAxis a.val)) := by
  have d := w.surveyed a l
  refine ⟨⟨t,w.one_at t,w.clear_lit cl,h,
    fun j _ => by rw [← leaves_set];exact sh.real j,?_,fun i => ?_,w.root.lit.color,fun _ => w.mark_at t,
    fun i r => ?_,fun i j _ _ _ e _ => by
      rw [w.contact e]
      change (if evalAt n y.1.2 i + evalAt n y.1.2 j = 0 then (trimmed D y.1.2).B i j else 0) =
        (trimmed D y.1.2).B i j
      rw [trim_at]
      by_cases l : y.1.2 i.val + y.1.2 j.val = 0 <;> simp [evalAt,l]⟩,w.full_add t,w.forming sh t⟩
  · exact Bind.archive (x:=compose y l) (w.surveyed_lit a l) sl inj
  · rfl
  · exact (Bind.weights (x:=compose y l) d i).trans (w.row_at t r)

variable (d : Traced R y Y)
  (r : Entries q R (w.block a) (side (small n y.1.1.1.2)) Q (evalAt n y.1.2) (paint n y) Y
    (fun j => l.2.1 (R.hub j).val) (compose y l).pages (takenPages l))
include r

include d in
theorem local_pair (cl : R.NoInside D.B)
    (t : w.res.full (R.ofAxis a.val)) (u : ¬w.parts.Broad a) :
    Entry q (Packing.point w.parts (side (small n y.1.1.1.2)) a) (w.logAfter Y a) (w.names Q a) a.val
      (evalAt n (later y).1.2) (paint n y) ((compose y l).asPair (a.val.val)) (compose y l).pages (takenPages (compose y l).result) := by
  have h := r.valid _ (w.self a)
  rw [w.small_empty d u (w.self a)] at h
  have e : Packing.point w.parts (side (small n y.1.1.1.2)) a = ((Packing.point R (side (small n y.1.1.1.2)) (R.ofAxis a.val)).1,(side (small n y.1.1.1.2)) a.val) := by
    refine Prod.ext ?_ rfl
    change (Packing.point w.parts (side (small n y.1.1.1.2)) a).1 = (Packing.point R (side (small n y.1.1.1.2)) (R.ofAxis a.val)).1
    ext i
    rw [point_mem,point_mem,w.joins]
    exact ⟨w.lone u,fun v => by rw [v];exact w.self _⟩
  have b := Entry.binary_change (R:=startHubs R y) (G:=w.guide.unitResolution)
    (k:=(R.ofAxis a.val)) (Q:=Q) (f:=w.guide.normLine (R.ofAxis a.val)) (A:=matrixForm D.form)
    (ρ:=evalAt n (later y).1.2) h (w.self a) (w.one_at t) (point_mem.mpr rfl)
    (fun _ v => w.clear_lit cl _ _ (point_mem.mp v)) ((side (small n y.1.1.1.2)) a.val)
  rw [e,logAfter,ite_eq_left t,ite_eq_right u,w.named t,
    Bind.asPair,Bind.at_source (x:=(compose y l)) (w.surveyed a l),(w.surveyed a l).old_at]
  exact b.keep (fun _ _ => rfl) (compose y l).protect

end

/-! Whenever the actual scan pushes a frame its page contains the computed decoder. Unrelated prices and inactive sibling histories are immaterial. -/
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

set_option maxHeartbeats 1600000 in
theorem local_entry (sh : Skew.Hubs.Shape R (evalAt n y.1.2) (paint n y) (fun i => forget (Q i)))
    (cl : R.NoInside D.B)
    (sl : Front.sparse R y.1.1) (inj : Function.Injective R.tip)
    (h : ∀ k ∈ w.block a, Q k ∅ 0 0 1 1) (d : Traced R y Y)
    (pos : 0 < l.1) (lim : n ≤ 4 * (massOf (small n y.1.1.1.2) + p + 1)) (nam : p ≤ n)
    (b : Entries q R (w.block a) (side (small n y.1.1.1.2)) Q (evalAt n y.1.2) (paint n y) Y
      (fun j => l.2.1 (R.hub j).val) (compose y l).pages (takenPages l))
    (t : w.res.full (R.ofAxis a.val))
    (v : Inside (small n y.1.1.1.2) E (Packing.point w.parts (side (small n y.1.1.1.2)) a) (w.logAfter Y a)) :
    Entry q (Packing.point w.parts (side (small n y.1.1.1.2)) a) (w.logAfter Y a) (w.names Q a) a.val
      (evalAt n (later y).1.2) (paint n y) ((compose y l).slots (a.val.val)) (compose y l).pages (takenPages (compose y l).result) := by
  have s := w.surveyed a l
  have z : Front.wideAt (compose y l).2.2.1 (a.val.val) = true ↔ w.res.full (R.ofAxis a.val) := w.view.full _
  by_cases y₀ : w.parts.Broad a
  · have c := w.assembled d b sl cl t y₀ v
    have e := w.local_row sh cl sl inj h t l
    have y₁ := Bind.full_entry (x:=(compose y l)) (G:=w.guide.unitResolution) (pin:=a.val)
      (w.surveyed_lit a l) e
      (q:=q) (Y:=Y) ⟨⟨c.valid⟩,c.pos,c.mark,c.up,c.cell⟩ (w.address a l)
      pos lim nam (z.mpr t) ((w.detected d b).mpr y₀)
      (fun b₀ => by
        obtain ⟨h₀,h₁⟩ := w.stays_class c b₀
        exact ⟨⟨h₀.child,h₀.live,h₀.color_eq⟩,h₁⟩)
      (fun s₀ => w.starts_class c d sl cl t s₀)
    rw [w.formed_point,logAfter,ite_eq_left t,ite_eq_left y₀,w.named t]
    exact y₁
  rw [Bind.at_slot (x:=(compose y l)) s,Bind.change,ite_eq_left (z.mpr t),
    ite_eq_right (mt (w.detected d b).mp y₀)]
  exact w.local_pair d b cl t y₀

end

end Inspection

end NR53.Front

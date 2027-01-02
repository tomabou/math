import NR53.InspectChoice
import NR53.SurveyStay
import NR53.HistoryClosed
import NR53.UseGated
import NR53.InspectSpread

/-! A single real row survey certifies all heavy child indices, simultaneously. -/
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

theorem formed_point (a : w.guide.Heads) (γ : Fin n → Bool) :
    Packing.point w.parts γ a = rangeOf R (w.block a) γ a.val := by
  refine Prod.ext ?_ rfl
  ext i
  exact point_mem.trans (w.joins.trans range_mem.symm)

theorem from_arrays (a : w.guide.Heads) (slots : Mem Slot) (live : Mem Bool)
    (eq : ∀ i : Fin n, live i.val = (slots i.val).head.1) :
    Survey.Matches
      (Survey.counts (y.1.1.1,y.1.1.2.1,(later y).1.1.2.1,live))
      R (w.block a) a.val (side (small n y.1.1.1.2))
      (fun j => (slots (R.hub j).val).head.1) :=
  ⟨rfl,w.root.data.length,w.root.data.bound,w.root.data.hub,fun _ => w.old_to_new,
    fun i => by change side (small n y.1.1.1.2) i = true ↔ i.val < y.1.1.1.2; simp [side,small],
    fun _ _ => eq _⟩

theorem key_good {x : Survey} {slots : H → Slot}
    (d : Survey.Matches x R (w.block a) a.val γ (fun j => (slots j).head.1))
    (mark : ∀ i, γ i = true ↔ i ∈ M) :
    modeKey M R γ (w.block a) a.val slots (x.keyAt x.hits a.val.val) := by
  intro j t
  rw [Survey.key_test d mark t, Survey.parent_rows d mark, Survey.child_rows d mark]
  rfl

theorem mono_part (m : k ∈ w.block a) :
    (Packing.point R γ k).1 ⊆ (rangeOf R (w.block a) γ a.val).1 :=
  fun _ t => range_mem.mpr (by rw [point_mem.mp t]; exact m)

theorem positive_rows (sl : Front.sparse R y.1.1) (h : w.parts.Broad a) :
    ((rangeOf R (w.block a) (side (small n y.1.1.1.2)) a.val).1 ∩ small n y.1.1.1.2).Nonempty := by
  obtain ⟨i,t,v⟩ := h.has_mark (w.sparse sl)
  exact ⟨i,mem_inter.mpr ⟨range_mem.mpr (w.joins.mp t),of_decide_eq_true v⟩⟩

end

/-! Read all normalized coefficients and cross-owner contact entries from the stationary and moving root arrays. -/
section

include w

open Wedge
theorem one_at (t : w.res.full (R.ofAxis a.val)) :
    w.guide.unitResolution.row (R.ofAxis a.val) a.val = 1 := by
  have h := w.guide.at_norm t
  rw [show w.guide.pin (R.ofAxis a.val) = a.val from Guide.at_head t] at h
  exact h

theorem row_at (t : w.res.full (R.ofAxis a.val)) (e : R.ofAxis i ∈ w.block a) :
    rawNorm (travel y).1 i.val = w.guide.unitResolution.row (R.ofAxis a.val) i := by
  rw [w.view.norm _ ((w.res.same e).mp t),w.guide.unitResolution.agree e]
  rfl

theorem mark_at (t : w.res.full (R.ofAxis a.val))
    (v : w.guide.unitResolution.row (R.ofAxis a.val) i ≠ 0) :
    side (small n y.1.1.1.2) i = side (small n y.1.1.1.2) a.val := by
  obtain ⟨b,h⟩ := w.root.lit.mono
  exact w.guide.unitResolution.one_grade w.root.lit.color (fun j => Bool.not_not j) h
    t v (ne_of_eq_of_ne (w.one_at t) one_ne_zero)

theorem contact (e : side (small n y.1.1.1.2) i = true) :
    (litData y).2.2.1 i.val j.val = ((trimmed D y.1.2).B i j) := by
  have t : i.val < (litData y).1.2 := by change i.val < y.1.1.1.2; simpa [side,small] using e
  exact (show (litData y).2.2.1 i.val j.val = edge (litData y) i.val j.val from
    (ite_eq_left t).symm).trans (w.root.lit.mat _ _)

theorem full_add (t : w.res.full (R.ofAxis a.val)) :
    ∃ d, ∀ i : Fin n, R.ofAxis i ∈ w.block a → i ≠ a.val →
      evalAt n (later y).1.2 i = evalAt n y.1.2 i + d := by
  refine ⟨-(↑(travel y).2:ℤ),fun i e v => ?_⟩
  rw [w.price,← w.guide.growing a t _ _ i (w.joins.mpr e)]
  simp [stretch,Ne.symm v,sub_eq_add_neg]

end

/-! Parts outside the full region keep their pin. All other axes in a part change price by one common amount. -/
section

include w
open Wedge Wedge.Recover
variable {p : ℕ} {Q : H → Tagged F (Fin n) (Fin p)} 
  {f : Fin n → Prop} {m : Fin n → Fin n}

theorem fixed_block (t : ¬w.res.full (R.ofAxis a.val)) : 
    ∀ k ∈ w.block a, k = R.ofAxis a.val :=
  fun _ l => (w.res.singleton l t).symm

theorem fixed_axis (t : ¬w.res.full (R.ofAxis a.val)) :
    w.parts.ofAxis i = a ↔ R.ofAxis i = R.ofAxis a.val :=
  w.joins.trans ⟨w.fixed_block t _,fun e => by rw [e];exact w.self a⟩

theorem fixed_hub (t : ¬w.res.full (R.ofAxis a.val)) :
    R.hub (R.ofAxis a.val) = a.val := w.guide.old_pin a t

theorem named (t : w.res.full (R.ofAxis a.val)) :
    w.names Q a = mount w.guide.unitResolution (R.ofAxis a.val) a.val
      (w.guide.normLine (R.ofAxis a.val)) (matrixForm D.form) Q :=
  ite_eq_left t

end

/-! Only the pivot of a marked child with a retained color can continue a class. A change from row to column is charged by a strict increase of the discrete score. -/
section

include w
open Packing
open scoped Classical
variable {M : Finset (Fin n)} {γ : Fin n → Bool}
  {Y : H → Finset (Sample (Fin n))}
open Packing.Sample
variable (sl : Front.sparse R y.1.1) (cl : R.NoInside D.B)
  (t : w.res.full (R.ofAxis a.val))
  (ix : ∀ i, γ i = true ↔ i.val < y.1.1.1.2)
  (mark : ∀ i, γ i = true ↔ i ∈ M)
include sl cl t ix mark

theorem shared_rows (l : k ∈ w.block a) (h : R.Broad k)
    (e : (Packing.point R γ k).1 ∩ M = (rangeOf R (w.block a) γ a.val).1 ∩ M) :
    a.val = R.hub k ∨ (γ (R.hub k) = true ∧ γ a.val = false) := by
  have u : ∀ i, R.ofAxis i ∈ w.block a → i.val < y.1.1.1.2 → R.ofAxis i = k := by
    intro i v r
    have m : i ∈ (rangeOf R (w.block a) γ a.val).1 ∩ M :=
      mem_inter.mpr ⟨range_mem.mpr v,(mark _).mp ((ix _).mpr r)⟩
    rw [← e] at m
    exact point_mem.mp (mem_inter.mp m).1
  exact (w.marked sl cl t l h u).imp_right fun c =>
    ⟨(ix _).mpr c.1,Bool.eq_false_iff.mpr (mt (ix _).mp c.2)⟩

theorem child_before (l : k ∈ w.block a) (h : R.Broad k) :
    Sample.le M (Packing.point R γ k) (rangeOf R (w.block a) γ a.val) := by
  apply Sample.advance (w.mono_part l)
  intro e
  rcases w.shared_rows sl cl t ix mark l h e with u|v
  · exact .inl (congrArg γ u.symm)
  exact .inr v

theorem one_color_pin (l : k ∈ w.block a) (h : R.Broad k)
    (e : color M (Packing.point R γ k) = color M (rangeOf R (w.block a) γ a.val)) :
    a.val = R.hub k := by
  have p : γ (R.hub k) = γ a.val := congrArg Prod.snd e
  rcases w.shared_rows sl cl t ix mark l h (congrArg Prod.fst e) with u|⟨v,d⟩
  · exact u
  exact (Bool.false_ne_true (d.symm.trans (p.symm.trans v))).elim

end

/-! The Boolean test used in the array update distinguishes exactly those heads needing stored records. No cardinality comparison of a set is a primitive. -/
section

include w

open Packing
variable {x : Survey} {γ : Fin n → Bool} {flag : H → Bool}
  (d : Survey.Matches x R (w.block a) a.val γ flag)
include d

theorem no_merge : x.mixed a.val.val = false ↔ ∀ k ∈ w.block a, k = R.ofAxis a.val := by
  rw [Survey.mixed_iff d (w.self a)]
  constructor
  · intro e k h
    have v : R.hub k ∈ {i | R.ofAxis i ∈ w.block a} := by
      change R.ofAxis (R.hub k) ∈ w.block a
      rwa [R.own]
    rw [e] at v
    exact (R.own k).symm.trans v
  exact fun u => Set.ext fun i => ⟨u _,fun e => by
    change R.ofAxis i ∈ w.block a
    rw [show R.ofAxis i = R.ofAxis a.val from e];exact w.self a⟩

theorem merged : x.mixed a.val.val = true ↔ ∃ k ∈ w.block a, k ≠ R.ofAxis a.val := by
  rw [← Bool.not_eq_false, w.no_merge d]
  push Not
  rfl

theorem broad_test (b : flag (R.ofAxis a.val) = true ↔ R.Broad (R.ofAxis a.val)) :
    (flag (R.ofAxis a.val) || x.mixed a.val.val) = true ↔ w.parts.Broad a := by
  rw [Bool.or_eq_true,w.split_heads,b,w.merged d]

end

/-! The same grow-or-keep decision on the mathematical history. Only parts with at least three axes acquire nontrivial records. -/
section

include w
open Packing
open scoped Classical
variable {M : Finset (Fin n)} {γ : Fin n → Bool}
  {Y : H → Finset (Sample (Fin n))}
open Packing.Sample
variable {E : Finset (Sample (Fin n))}

omit w in
structure Traced (R : Hubs D H) (y : Drive F) (Y : H → Finset (Sample (Fin n))) : Prop where
  past : ∀ j, Past (small n y.1.1.1.2) (Packing.point R (side (small n y.1.1.1.2)) j) (Y j)
  broad : ∀ j, Packing.point R (side (small n y.1.1.1.2)) j ∈ Y j ↔ R.Broad j

omit w in
theorem Traced.group (d : Traced R y Y) (S : Set H) :
    Parts (small n y.1.1.1.2) S (Packing.point R (side (small n y.1.1.1.2))) Y :=
  ⟨fun j _ => d.past j,fun _ _ _ _ h => points_disjoint h⟩

omit w in
theorem Traced.empty (h : Traced R y Y) (v : ¬R.Broad k) : Y k = ∅ :=
  (h.past k).last.resolve_right (mt (h.broad _).mp v)

def logAfter (Y : H → Finset (Sample (Fin n))) (a : w.guide.Heads) :=
  if w.res.full (R.ofAxis a.val) then
    if w.parts.Broad a then spanLog R (w.block a) (side (small n y.1.1.1.2)) a.val Y else ∅
  else Y (R.ofAxis a.val)

theorem kept_point (t : ¬w.res.full (R.ofAxis a.val)) :
    Packing.point w.parts γ a = Packing.point R γ (R.ofAxis a.val) := by
  refine Prod.ext ?_ (congrArg γ (w.fixed_hub t).symm)
  ext i
  exact point_mem.trans ((w.fixed_axis t).trans point_mem.symm)

theorem kept_broad (t : ¬w.res.full (R.ofAxis a.val)) :
    w.parts.Broad a ↔ R.Broad (R.ofAxis a.val) :=
  ⟨w.single_large (w.fixed_block t),w.carry_large (w.self a)⟩

theorem small_empty (h : Traced R y Y) (v : ¬w.parts.Broad a)
    (l : k ∈ w.block a) : Y k = ∅ :=
  h.empty (mt (w.carry_large l) v)

theorem side_ix (i : Fin n) : (side (small n y.1.1.1.2)) i = true ↔ i.val < y.1.1.1.2 := by
  simp [side,small]

end

/-! Forward construction of the finite laminar sample family, and the reverse inheritance of every child's full past. -/
section

include w
open Packing
open scoped Classical
variable {M : Finset (Fin n)} {γ : Fin n → Bool}
  {Y : H → Finset (Sample (Fin n))}
open Packing.Sample
variable {E : Finset (Sample (Fin n))}

variable (sl : Front.sparse R y.1.1) (cl : R.NoInside D.B) (d : Traced R y Y)
include sl cl d

theorem log_le (t : w.res.full (R.ofAxis a.val)) (l : k ∈ w.block a) (e : Packing.point R (side (small n y.1.1.1.2)) k ∈ Y k) :
    Sample.le (small n y.1.1.1.2) (Packing.point R (side (small n y.1.1.1.2)) k) (rangeOf R (w.block a) (side (small n y.1.1.1.2)) a.val) :=
  w.child_before sl cl t w.side_ix (fun _i => decide_eq_true_iff) l ((d.broad k).mp e)

theorem next_log : Traced w.parts (later y) (w.logAfter Y) := by
  constructor
  · intro b
    change Past (small n y.1.1.1.2) (Packing.point w.parts (side (small n y.1.1.1.2)) b) _
    by_cases t : w.res.full (R.ofAxis b.val)
    · rw [w.formed_point,logAfter,ite_eq_left t]
      split
      next h => exact (d.group _).join (w.positive_rows sl h) (fun _ => w.log_le sl cl d t)
      exact atom _ _
    rw [w.kept_point t,logAfter,ite_eq_right t]
    exact d.past _
  intro b
  change Packing.point w.parts (side (small n y.1.1.1.2)) b ∈ _ ↔ _
  by_cases t : w.res.full (R.ofAxis b.val)
  · rw [w.formed_point,logAfter,ite_eq_left t]
    split
    next h => exact iff_of_true (mem_insert_self _ _) h
    next h => exact iff_of_false (notMem_empty _) h
  rw [w.kept_point t,logAfter,ite_eq_right t,d.broad,w.kept_broad t]

theorem child_scope (l : k ∈ w.block a)
    (v : Inside (small n y.1.1.1.2) E (Packing.point w.parts (side (small n y.1.1.1.2)) a) (w.logAfter Y a)) :
    Inside (small n y.1.1.1.2) E (Packing.point R (side (small n y.1.1.1.2)) k) (Y k) := by
  by_cases t : w.res.full (R.ofAxis a.val)
  · by_cases h : w.parts.Broad a
    · rw [w.formed_point,logAfter,ite_eq_left t,ite_eq_left h] at v
      exact (d.group _).child l v (w.log_le sl cl d t l)
    rw [w.small_empty d h l]
    exact ⟨empty_subset _,fun e => (notMem_empty _ e).elim⟩
  rw [w.kept_point t,logAfter,ite_eq_right t] at v
  rw [w.fixed_block t k l]
  exact v

end

end Inspection

end NR53.Front

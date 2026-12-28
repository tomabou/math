import GMP.Shell.Meta

/-!
# The metadata, direct labels and central query list used by a sweep

Each physical record can use two global indices. This fixed reservation
lets the decoder locate the zero copy of a shell step directly, without
sorting by a compound key. Only direct first slots get an input label.
-/

namespace GMP.Shell

open GMP.Cost GMP.Reduction.ArrayCode Meta

abbrev Registry := Array Meta × Array ℕ × Array (ℕ × ℕ)
abbrev Source := (ℕ × ℕ) × Array Meta

def arrays (a : Array Meta) (m h n len : ℕ) :=
  Cost.bind (fill blank len (metaAt a h)) fun rows =>
  Cost.bind (fill m len (decoration a m)) fun labels =>
  Cost.bind (collect (0,0) n (atCenter a h) indices) fun tests =>
  ret (rows,labels,tests)

def registry (x : Source) : Run Registry :=
  Cost.bind (size x.2) fun n =>
  Cost.bind (Cost.mul 2 n) fun len =>
  arrays x.2 x.1.1 x.1.2 n len

section Syntax

variable {F E : Type} [Field F] [DecidableEq F]

theorem checkedArrays {a : E → Array Meta} {m h n len : E → ℕ}
    (ha : View F a) (hm : View F m) (hh : View F h) (hn : View F n) (hl : View F len) :
    Checked F (fun z => keep z (arrays (a z) (m z) (h z) (n z) (len z))) := by
  have rows := checkedFill hl (.lit scalarMeta blank) (exprMetaAt.focus (.pair ha hh))
  have labels := checkedFill (E := E × Array Meta) (.comp (.fst .arg) hl)
    (.comp (.fst .arg) hm) (exprDecoration.focus (.comp (.fst .arg) (.pair ha hm)))
  let T := (E × Array Meta) × Array ℕ
  have gen : Reads F (fun _ : T => indices) := Expr.input (.snd .arg) exprIndices
  have tests := checkedCollect (E := T) (.comp (.fst (.fst .arg)) hn)
    (.lit (.pair .index .index) (0,0))
    (exprAtCenter.focus (.comp (.fst (.fst .arg)) (.pair ha hh))) gen
  have mv : Move F (fun z : T × Array (ℕ × ℕ) =>
      (z.1.1.1,z.1.1.2,z.1.2,z.2)) := .comp .assoc .assoc
  exact Checked.pipe rows (Checked.pipe labels (Checked.pipe tests (.value mv)))

theorem checkedRegistry : Checked F registry := by
  unfold registry
  apply letChecked
  · exact .size (.snd .arg)
  apply letChecked
  · exact .idx .mul (.lit .index 2) (.snd .arg)
  have out := checkedArrays (F := F) (a := fun z : (Source × ℕ) × ℕ => z.1.1.2)
    (m := fun z => z.1.1.1.1) (h := fun z => z.1.1.1.2)
    (n := fun z => z.1.2) (len := fun z => z.2)
    (by certify_cost) (by certify_cost) (by certify_cost) (by certify_cost) (.snd .arg)
  exact .output out .snd

end Syntax

def queries (a : Array Meta) (h : ℕ) :=
  ((List.range a.size).filter (fun i => decide (central h (readAt a i)))).map
    fun r => (firstId r,secondId r)

structure Listed (a : Array Meta) (m h : ℕ) (z : Registry) : Prop where
  rows : z.1.size = 2*a.size
  labels : z.2.1.size = 2*a.size
  contents : ∀ i < 2*a.size, z.1[i]? = some (entry a h i)
  tag : ∀ i < 2*a.size, z.2.1[i]? = some (label a m i)
  tests : z.2.2.toList = queries a h

theorem registry_spec (a : Array Meta) (m h : ℕ) :
    Listed a m h (registry ((m,h),a)).1 ∧
    (registry ((m,h),a)).2 ≤ 19 + 104*a.size := by
  obtain ⟨rs,rows,rc⟩ := fill_spec (n := 2*a.size) blank
    (fun i _ => (metaAt_spec a h i).2)
  obtain ⟨ls,labels,lc⟩ := fill_spec (n := 2*a.size) m
    (fun i _ => (decoration_spec a m i).2)
  obtain ⟨qs,qc⟩ := collect_spec (n := a.size) (0,0)
    (fun i _ => atCenter_cost a h i)
    (g := indices) (e := 4) (fun _ _ => le_rfl)
  simp only [registry,Cost.bind,size,Cost.mul,arrays,ret]
  refine ⟨⟨rs,ls,?_,?_,?_⟩,by omega⟩
  · exact fun i hi => (rows _ hi).trans (congrArg some (metaAt_spec a h i).1)
  · exact fun i hi => (labels _ hi).trans (congrArg some (decoration_spec a m i).1)
  · have eq (i : ℕ) : (atCenter a h i).1 = decide (central h (readAt a i)) :=
      Bool.eq_iff_iff.mpr ((atCenter_spec _ _ _).trans decide_eq_true_iff.symm)
    simp only [qs,selected,queries,eq,indices_eq]

variable {a : Array Meta} {m h : ℕ} {z : Registry}

theorem Listed.first (d : Listed a m h z) (r : ℕ) (hr : r < a.size) :
    z.1[firstId r]? = some (readAt a r) :=
  (d.contents _ (by unfold firstId; omega)).trans (congrArg some (entry_first a h r))

theorem Listed.second (d : Listed a m h z) (r : ℕ) (hr : r < a.size) :
    z.1[secondId r]? = some (if central h (readAt a r) then readAt a r else blank) :=
  (d.contents _ (by unfold secondId; omega)).trans (congrArg some (entry_second a h r))

theorem Listed.direct (d : Listed a m h z) (r : ℕ) (hr : r < a.size) :
    z.2.1[firstId r]? = some (if (readAt a r).kind = 1 then r/2 else m) :=
  (d.tag _ (by unfold firstId; omega)).trans (congrArg some (label_first a m r))

theorem Listed.dummy (d : Listed a m h z) (r : ℕ) (hr : r < a.size) :
    z.2.1[secondId r]? = some m :=
  (d.tag _ (by unfold secondId; omega)).trans (congrArg some (label_second a m r))

theorem Listed.query (d : Listed a m h z) (x : ℕ × ℕ) :
    x ∈ z.2.2.toList ↔ ∃ r < a.size, central h (readAt a r) ∧ x = (firstId r,secondId r) := by
  simp only [d.tests,queries,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨r,⟨hr,c⟩,eq⟩
    exact ⟨r,hr,c,eq.symm⟩
  · rintro ⟨r,hr,c,eq⟩
    exact ⟨r,⟨hr,c⟩,eq.symm⟩

theorem Listed.once (d : Listed a m h z) : z.2.2.toList.Nodup := by
  rw [d.tests,queries]
  apply List.Nodup.map _ (List.nodup_range.filter _)
  intro r s eq
  have same : 2*r = 2*s := congrArg Prod.fst eq
  omega

end GMP.Shell

import Rank2.Forest.LineScan

/-! Testing the self-blocks after a successful line check.
The work over all components is proportional to the number of sites
times the panel width plus the cost of one lazy read per site. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Challenge
open Internal Circuit Code Run
open scoped Classical

variable {m p w h : ℕ} {K I : Type} [Field K] [Fintype I] [DecidableEq K]
    {B D : Support m} {T : Tree B} {A : Wire} {g : Gauge K} {x : A K}
    {C : Mid m K} {R : EntryTable m p K} {v u z : Probe p K}
    {r : Bank A (Line m) I} {b : Bank A (Line m) Unit}
    {e : I → Fin p} {q : Reader A (Key m (Channel p) Unit)}
    {a : Pointers D p} {hd : Inside B D}

def selfScan (hd : Inside B D) (a : Pointers D p) (q : Reader A (Key m (Channel p) Unit)) :
    Select A (Challenge B p) :=
  (Flow.first (fun t : Fin (count B) => Draft.edgeTest q (Component.points B t) (Component.points B t))
    (Online.ordered Finset.univ)).bind fun t =>
    match t with
    | none => .label .pass
    | some i =>
      let j := Component.points B i
      let hj := Component.mem (Component.points_cover B) i
      let d := (a.spot j (hd _ hj)).2
      .label (.sealed (.self j d d hj))

set_option maxRecDepth 4000 in
theorem self_checked (hq : Supplies g q x (Board.place C R v z).read w h)
    (ha : a.Valid R) (hl : OnLine B (R*v) (actual R)) :
    Selects g (selfScan hd a q) x (Valid (B := B) C R v)
      (count B*(Draft.work w+1)) (Draft.peak h) := by
  have ht := Selects.first
    (q := fun t : Fin (count B) => Draft.edgeTest q (Component.points B t) (Component.points B t))
    (F := fun t => decide (orient C (R*v) (Component.points B t) (Component.points B t) ≠ 0))
    (l := (Online.ordered Finset.univ)) (fun t _ => Draft.edge_checked hq _ _)
  simp only [Online.length_ordered,Finset.card_univ,Fintype.card_fin] at ht
  unfold selfScan
  refine (ht.bind (v := 0) (b := 0) ?_).weaken ?_ (by omega)
  rintro (_|i) hi
  · refine Selects.label (show Screen B C (R*v) R from ⟨hl,?_⟩)
    intro j hj
    simpa using not_not.mp (of_decide_eq_false (hi (Component.locate (Component.points_cover B) j hj) (by simp)))
  · refine Selects.label (valid_self (Component.mem (Component.points_cover B) i) hl ?_ (of_decide_eq_true hi.2))
    intro he
    exact ha _ (hd _ (Component.mem (Component.points_cover B) i))
      (congrArg (fun u : Vec K => u (a.spot (Component.points B i) (hd _ (Component.mem (Component.points_cover B) i))).1 ()) he)
  · exact le_rfl

def examine (hd : Inside B D) (T : Tree B) (a : Pointers D p)
    (q : Reader A (Key m (Channel p) Unit)) (e : I → Fin p)
    (r : Bank A (Line m) I) (b : Bank A (Line m) Unit) : Select A (Challenge B p) :=
  let root : Select A (Fin 2) := .branch (.isZero (b (T.root,0) ())) (.label 1) (.label 0)
  root.bind fun k =>
    (scan B (T.root,k) b e r).bind fun t =>
      match t with
      | some i => .label (.pair (T.root,k) (row i) (e i.2.2) T.mem i.1.property)
      | none => selfScan hd a q

def bill (n w : ℕ) := 6+2*n*23+(Draft.work w+1)

theorem examined (T : Tree B) (hq : Supplies g q x (Board.place C R v z).read w h)
    (ha : a.Valid R) (hl : Live B (R*v))
    (hb : Delivers g b x (R*u) 4 h) (hr : Delivers g r x (R.submatrix id e) 4 h)
    (hu : Live B (R*u)) (hp : RankPanel B R (R*u) e) :
    Selects g (examine hd T a q e r b) x (Valid (B := B) C R v)
      (count B*bill (Fintype.card I) w) (Draft.peak h) := by
  have hroot : Selects g (.branch (.isZero (b (T.root,0) ())) (.label 1) (.label 0)) x
      (fun i => i = pivotIndex (R*u) T.root) 6 h := by
    apply (Selects.zero (v := 0) (b := 0) (hb (T.root,0) ()) ?_ ?_).weaken le_rfl (by omega)
    · intro hh
      exact Selects.label (ite_eq_left hh).symm
    · intro hh
      exact Selects.label (ite_eq_right hh).symm
  unfold examine
  refine (hroot.bind (v := count B*(2*Fintype.card I)*23 + count B*(Draft.work w+1))
    (b := Draft.peak h) ?_).weaken ?_ (by unfold Draft.peak; omega)
  · rintro k rfl
    have ht := scanned hb hr hp (T.inputPos (R*u)) T.mem (pivot_ne (hu _ T.mem))
    refine (ht.bind (v := count B*(Draft.work w+1)) (b := Draft.peak h) ?_).weaken
      le_rfl (by unfold Draft.peak; omega)
    rintro (_|i) hi
    · have hm := (line_iff (q := T.inputPos (R*v)) (v := v) T.mem
        (pivot_ne (hl _ T.mem))).mpr (OnLine.noRankTwo hi)
      exact self_checked hq ha hm
    · exact Selects.label (valid_minor hi)
  · have hn := Seal.pos T.mem
    unfold bill
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega

end Rank2.Forest.Challenge

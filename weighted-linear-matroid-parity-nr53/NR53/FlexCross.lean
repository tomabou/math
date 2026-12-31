import NR53.FlexRule
import NR53.FlexPass
import NR53.FlexFlags

/-! A departing pair can be written back locally. In a preserved large class all other directions refer either to themselves or to the center of its unique large child. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}

section

omit [DecidableEq F] in
theorem disjoint_refs (v : At n p w k a) (g : p k ≠ p i) (h : p j = p i) :
    Avoid i j a := by
  have f (l : ℕ) (y : p l = p k) : l ≠ i ∧ l ≠ j :=
    ⟨fun e => g (y.symm.trans (congrArg p e)),fun e => g (y.symm.trans ((congrArg p e).trans h))⟩
  exact ⟨f _ v.members.1,f _ v.members.2⟩

theorem isolated (c : Classes n p) (x : i < n) (z : i ≠ 0) (e : ¬ Large n p i)
    (r : j < n) (l : p j = p i) (g : j ≠ i) : Alone n p i j := by
  refine ⟨z,fun h => c.real i x z (l.symm.trans ((congrArg p h).trans c.origin)),g.symm,?_⟩
  intro k t d f w F _ b y
  exact disjoint_refs y (fun a => (at_most_two e x r l g t a).elim d f) l

theorem separates (q : Alone n p i j) (a : Refines n p u)
    (x : i < n) (r : j < n) (l : p j = p i)
    (y : Large n u i) (s : ¬Large n p i) (e : Retains n m p u (u i)) :
    Alone n u i j := by
  have t (k : ℕ) (h : p k = p i) : u i ≠ k := by
    intro b
    exact s ((large_congr ((congrArg p b).trans h)).mp e.2.1)
  have v : u j = u i := by rw [← a _ r,l,a _ x]
  refine ⟨q.one,q.two,q.diff,?_⟩
  intro k w h d w' F _ b z
  by_cases g : u k = u i
  · have n₁ := t i rfl
    have n₂ := t j l
    rcases z.clustered ((large_congr g).mpr y) with f|f
    · rw [f];exact ⟨⟨h,d⟩,h,d⟩
    rw [f];exact ⟨⟨h,d⟩,fun k => n₁ (g.symm.trans k),fun k => n₂ (g.symm.trans k)⟩
  exact disjoint_refs z g v

theorem Detach.mate (h : Detach n m p u o i) (x : i < n)
    (a : Refines n p u) (c : Classes n p) (v : Classes n u) :
    let j := otherAt (tables n m p u) i
    j < n ∧ p j = p i ∧ Alone n (basisOf p u o) i j := by
  have r : i ≠ 0 := fun e => v.origin_small (e ▸ h.2.2.1)
  obtain ⟨k,y,t,d⟩ := c.mate _ x r
  have g := witness (m:=m) y (t.trans h.1) (fun e => d (e.trans h.1.symm))
  let j := otherAt (tables n m p u) i
  have l : p j = p i := g.2.1.trans h.1.symm
  have q := isolated c x r h.2.1 (show j < n from g.1) l g.2.2
  refine ⟨g.1,l,?_⟩
  cases o
  · exact separates q a x g.1 l h.2.2.1 h.2.1 (h.2.2.2.resolve_left Bool.false_ne_true)
  exact q

end

/-! Two scans of the class numbers. Each index generates at most one transfer per side. Rejected commands still issue a charged neutral query. -/
def action (F : Type) [Field F] (t : ℕ) (b o : Bool) (w : ℕ) (x : Charts) (r : ℕ) : Command F :=
  if sendAt x o r then wholePart F t b o w (basisOf x.1.1 x.1.2 o) r
  else if freeAt x o r then free F t b w r (otherAt x r) else idleAt F t b

def series (F : Type) [Field F] (t : ℕ) (b o : Bool) (n m : ℕ) (p u : Mem ℕ) : Tape F :=
  action F t b o (span m n b) (tables n m p u)

def sectionTape (F : Type) [Field F] (t : ℕ) (o : Bool) (n m : ℕ) (p u : Mem ℕ) : Tape F :=
  stitch (series F t true o n m p u) n (series F t false o n m p u)

theorem quiet_action {x : Charts} : Neutral (action F t b o w x i) := by
  unfold action;split_ifs
  · exact part_neutral
  · exact free_neutral
  simp [Neutral,idleAt,plain,word,tag]

theorem choose_bulk (a : Refines n p u) (l : m ≤ n) (h : Bulk n m p u o i) :
    series F t b o n m p u i = wholePart F t b o (span m n b) (basisOf p u o) i := by
  rw [series,action,ite_eq_left ((check_send a l).mpr h)]
  rfl

theorem choose_pair (a : Refines n p u) (l : m ≤ n) (v : Classes n u) (x : i < n)
    (h : Detach n m p u o i) :
    series F t b o n m p u i =
      free F t b (span m n b) i (otherAt (tables n m p u) i) := by
  rw [series,action,ite_eq_right (mt (check_send a l).mp h.excludes),
    ite_eq_left ((check_free a l v x).mpr h)]

theorem action_safe (d : Holds n m (basisOf p u o) z) (x : i < n)
    (a : Refines n p u) (c : Classes n p) (v : Classes n u) :
    Admits z (series F t b o n m p u i) := by
  unfold series action;split
  next y =>
    have j := ((check_send a d.sub).mp y).large
    exact part_safe d j.2 j.1
  split
  next y =>
    have h := ((check_free a d.sub v x).mp y).mate x a c v
    have r : Classes n (basisOf p u o) := by cases o;exact v;exact c
    exact free_safe d r h.2.2
  exact idle_valid d.nonempty

theorem series_ok (a : Refines n p u) (c : Classes n p) (v : Classes n u) :
    Transfer n m (basisOf p u o) (series F t b o n m p u) n :=
  ⟨fun _ _ => quiet_action,fun h _ x => action_safe h x a c v⟩

theorem section_ok (a : Refines n p u) (c : Classes n p) (v : Classes n u) :
    Transfer n m (basisOf p u o) (sectionTape F t o n m p u) (n+n) :=
  (series_ok a c v).join (series_ok a c v)

theorem present (x : i < n) :
    ∃ k < n+n, sectionTape F t o n m p u k = series F t b o n m p u i := by
  cases b
  · exact ⟨n+i,by omega,by rw [sectionTape,stitch,ite_eq_right (by omega),Nat.add_sub_cancel_left]⟩
  exact ⟨i,by omega,by rw [sectionTape,stitch,ite_eq_left x]⟩

/-! For either a merge or an opening the generated tape preserves the represented matrix and yields the held-direction invariant for the new partition. -/
namespace Crossing
variable (cr : Crossing n m p u)

include cr

theorem cover (h : Holds n m (basisOf p u o) z) (x : i < span m n b)
    (g : ¬Common n (basisOf p u o) (landing p u o) i) :
    side z b i = site i ∨ ∃ j < n+n, Clears (sectionTape F t o n m p u j) b i := by
  have l := x.trans_le (h.small b)
  rcases cr.altered l g with y|y
  · let r := basisOf p u o i
    have a := cr.fromClasses o
    have f := (large_congr (a.fixed _ l)).mp y.large.2
    by_cases v : r < span m n b
    · obtain ⟨k,d,w⟩ := present (F:=F) (t:=t) (o:=o) (p:=p) (u:=u) (m:=m) (b:=b) (a.bound _ l)
      right
      refine ⟨k,d,?_⟩
      rw [w,choose_bulk cr.refines cr.size y]
      exact part_clears x rfl v
    exact Or.inl ((h.charts _ _ (x.trans_le (h.room b))).absent f (le_of_not_gt v))
  have a := cr.fine.bound i l
  obtain ⟨k,d,w⟩ := present (F:=F) (t:=t) (o:=o) (p:=p) (u:=u) (m:=m) (b:=b) a
  right
  refine ⟨k,d,?_⟩
  rw [w,choose_pair cr.refines cr.size cr.coarse a y]
  obtain ⟨c,e,f⟩ := y.mate a cr.refines cr.fine cr.coarse
  exact free_clears x (at_most_two y.2.1 a c e f.diff.symm l (cr.fine.fixed _ l).symm)

theorem correct (h : Holds n m (basisOf p u o) z) :
    let Q := sectionTape F t o n m p u
    Valid Q z (n+n) ∧ Holds n m (landing p u o) (frames Q z (n+n)) ∧
      values Q B (n+n) = B := by
  have a := section_ok (F:=F) (t:=t) (m:=m) (o:=o) cr.refines cr.fine cr.coarse
  exact ⟨(a.kept h).valid,a.rebase (cr.toClasses _) h (fun _ _ x => cr.cover h x),a.values⟩

end Crossing

end NR53.Held.Online.Flex

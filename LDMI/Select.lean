import LDMI.Release

/-! Lexicographic selection by scalar tests. The mask of nonempty
rows is formed first. A minimum in an array order can then be found
by a quadratic scan. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {t : Wood V} {x i j k h b u v : V} {z : Site V} {J S P : Finset V}
  {lt rt : V → V → Bool}
set_option linter.unusedSectionVars false

namespace Sweep
variable (w : Sweep V)

def first (S : Finset V) (lt : V → V → Bool) (base : V) : V :=
  w.select (fun i => i ∈ S ∧ ∀ j ∈ S, ¬lt j i) base

theorem earliest (base : V) (o : Ordered S lt) (ne : S.Nonempty) :
    w.first S lt base ∈ S ∧ ∀ i ∈ S, ¬lt i (w.first S lt base) := by
  obtain ⟨i,hi,q⟩ := exists_min_image S (depth S lt) ne
  apply w.selected (p := fun i => i ∈ S ∧ ∀ j ∈ S, ¬lt j i)
  exact ⟨i,hi,fun j hj e => (o.depth_lt hj hi e).not_ge (q j hj)⟩

def rows (p : V → V → Bool) := univ.filter fun i => ∃ j ∈ univ, p i j
def row (p : V → V → Bool) (i : V) := univ.filter fun j => p i j

@[simp] theorem mem_rows {p : V → V → Bool} : i ∈ rows p ↔ ∃ j, p i j := by simp [rows]
@[simp] theorem mem_row {p : V → V → Bool} : j ∈ row p i ↔ p i j := by simp [row]

def lex (p : V → V → Bool) (lt rt : V → V → Bool) (base : V) :=
  let i := w.first (rows p) lt base
  (i,w.first (row p i) rt base)

theorem lex_spec {p : V → V → Bool} (base : V) (ol : Ordered (rows p) lt)
    (orow : ∀ i, Ordered (row p i) rt)
    (ne : ∃ i j, p i j) :
    let q := w.lex p lt rt base
    p q.1 q.2 ∧ (∀ i j, p i j → ¬lt i q.1) ∧ ∀ j, p q.1 j → ¬rt j q.2 := by
  obtain ⟨i,ne⟩ := ne
  obtain ⟨m,g⟩ := w.earliest base ol ⟨_,mem_rows.mpr ne⟩
  obtain ⟨j,hj⟩ := mem_rows.mp m
  obtain ⟨n,h⟩ := w.earliest base (orow _) ⟨_,mem_row.mpr hj⟩
  exact ⟨mem_row.mp n,fun _ _ e => g _ (mem_rows.mpr ⟨_,e⟩),fun _ e => h _ (mem_row.mpr e)⟩

def leader (t : Wood V) (u v : V) := w.first (t.branch u v) t.lt u

theorem leader_eq (a : Forest I r z t) (p : Trail t h u (t.branch u v)) :
    w.leader t u v = h := by
  obtain ⟨m,n⟩ := w.earliest u (a.ord.sub p.act) ⟨_,p.start⟩
  exact by_contra fun e => n h p.start (p.first a m e)

theorem fork (a : Forest I r z t) (p : Contact r t u v) :
    Fork t u v (w.leader t u v) (w.leader t v u) := by
  obtain ⟨h,k,g⟩ := p.fork a
  rw [w.leader_eq a g.left,w.leader_eq a g.right]
  exact g

def fresh (base : V) (f : Frame V) (d : Dual V W) :=
  w.select (fun i => i ∈ f.bank ∧ i ∉ d.cuts) base

theorem free (base : V) (a : Forest I r z t) : w.fresh base I.f r.d ∈ I.f.bank \ r.d.cuts := by
  obtain ⟨i,hi⟩ := a.reserve a.equip a.space
  exact mem_sdiff.mpr (w.selected (p := fun i => i ∈ I.f.bank ∧ i ∉ r.d.cuts) base
    ⟨i,mem_sdiff.mp hi⟩)

end Sweep

theorem Sweep.ordered (w : Sweep V) (S : Finset V) :
    Ordered S (fun i j => decide (w.seq.idxOf i < w.seq.idxOf j)) := by
  constructor
  · intro x _ y _ n
    simp only [decide_eq_true_eq]
    have t : w.seq.idxOf x ≠ w.seq.idxOf y := fun h => n ((List.idxOf_inj (w.all x)).mp h)
    omega
  · intro i _; simp
  · simp only [decide_eq_true_eq]
    exact fun _ _ _ _ _ _ e p => e.trans p

end LDMI

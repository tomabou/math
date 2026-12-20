import LDMI.Merge

/-! During a contraction a cell of a new path has at most one
contributing old block on each arm. Build the inverse owner array
once for each arm. The formula below is valid even for unused rows. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] {t : Wood V}
  {h k u v b x i : V} {P Q T : Finset V}
set_option linter.unusedSectionVars false

namespace Wood
def atSpan (t : Wood V) (a : V → V) (Q : Finset V) (h x : V) (T : Finset V) :=
  univ.filter fun i =>
    let j := a (t.own i)
    (j ∈ Q ∧ ((j ≠ h ∧ i ∈ t.base (t.own j)) ∨ (j ≠ x ∧ i ∈ t.last j))) ∨ i ∈ T

def laneRows (t : Wood V) (w : Sweep V) (f : Frame V) (b u v h k : V) :=
  let Q := t.branch v u
  let a := t.atNode w Q
  let L := t.run (t.branch u v) h u
  fun x =>
    let y := a (t.own x)
    if x ∈ t.active then
      insert (f.mate b) (t.base (t.own k) ∪ t.atSpan a (t.upto Q y) k y (t.last x))
    else
      t.takeIn (t.own x) x ∪
        t.remainder f b (t.own h) L (t.atSpan a (t.fromAt Q y) y v (t.last v))

def table (t : Wood V) (w : Sweep V) (f : Frame V) (b u v h k : V) : Menu V :=
  let J := t.arc (t.branch v u)
  let first := t.laneRows w f b u v h k
  let second := t.laneRows w f b v u k h
  ⟨t.newKeys (t.both u v) (t.own h),t.extended (t.own h),fun x =>
    if t.own x ∈ J then first x else second x⟩
end Wood

variable [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]
  {I : Problem V K W} {r : State V K W} {z : Site V}

theorem Trail.atSpan (p : Trail t k v P) (a : Forest I r z t) (s : t.own k ∈ t.seen)
    (w : Sweep V) (e : Q ⊆ P) (h x : V) (T : Finset V) :
    t.atSpan (t.atNode w P) Q h x T = t.span Q h x T := by
  ext i
  let j := t.atNode w P (t.own i)
  have lookup : ∀ l ∈ Q, i ∈ t.area r.d (t.own l) → j = l := by
    intro l hl m
    have u := e hl
    have q := a.owner (a.reach (p.act u)) m
    have eq : t.own i ∈ t.arc P := q.symm ▸ t.arc_mem u
    obtain ⟨x,y⟩ := Wood.atNode_spec w eq
    exact p.inj a x u (y.trans q)
  simp only [Wood.atSpan,mem_filter,mem_univ,true_and,Wood.span,mem_union,mem_biUnion,mem_erase]
  constructor
  · rintro (⟨q,(⟨n,m⟩|⟨n,m⟩)⟩|m)
    · exact .inl (.inl ⟨_,⟨n,q⟩,m⟩)
    · exact .inl (.inr ⟨_,⟨n,q⟩,m⟩)
    exact .inr m
  rintro ((⟨l,⟨n,q⟩,m⟩|⟨l,⟨n,q⟩,m⟩)|m)
  · have eq := lookup l q (a.base_area (p.seen a s (t.arc_mem (e q))) m)
    unfold j at eq
    rw [eq]
    exact .inl ⟨q,.inl ⟨n,m⟩⟩
  · have eq := lookup l q (a.last_area (p.act (e q)) m)
    unfold j at eq
    rw [eq]
    exact .inl ⟨q,.inr ⟨n,m⟩⟩
  exact .inr m

theorem Trail.lanes (p : Trail t k v (t.branch v u)) (a : Forest I r z t)
    (s : t.own k ∈ t.seen) (w : Sweep V) (b h : V) :
    t.laneRows w I.f b u v h k = t.lanePath w I.f b u v h k := by
  funext x
  simp only [Wood.laneRows,Wood.lanePath,Wood.frontPath,Wood.backPath]
  rw [p.atSpan a s w (Q := t.upto _ _) (filter_subset ..),
    p.atSpan a s w (Q := t.fromAt _ _) (filter_subset ..)]
  rfl

theorem Fork.table (p : Fork t u v h k) (a : Forest I r z t)
    (s : t.own h ∈ t.seen) (w : Sweep V) (b : V) :
    t.table w I.f b u v h k = t.merged w I.f b u v h k := by
  simp only [Wood.table,p.left.lanes a s,p.right.lanes a (p.heads a s).1]
  rfl

end LDMI

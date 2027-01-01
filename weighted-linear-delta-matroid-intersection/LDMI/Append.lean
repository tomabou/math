import LDMI.Gather

/-! The old active order is an initial segment. Inlets are ordered by
decreasing parent, then by their position before, at, or after the selected
entry. Within a phase, the first arm comes first. -/
open Finset
namespace LDMI
variable {V D : Type*} [DecidableEq V] [DecidableEq D]
  {x y i j k h a b u v : V} {t : Wood V} {J P Q S L : Finset V}
  {lt : V → V → Bool}
set_option linter.unusedSectionVars false

def rankBy (f : V → D) (r : D → D → Bool) (s : V → V → Bool) (i j : V) :=
  if f i = f j then s i j else r (f i) (f j)

theorem Ordered.byKey (f : V → D) {r : D → D → Bool} {s : V → V → Bool}
    (o : Ordered (S.image f) r)
    (fib : ∀ z, Ordered (S.filter fun i => f i = z) s) :
    Ordered S (rankBy f r s) := by
  constructor
  · intro i hi j hj ne
    by_cases eq : f i = f j
    · have m := (fib (f i)).trich i (mem_filter.mpr ⟨hi,rfl⟩) j (mem_filter.mpr ⟨hj,eq.symm⟩) ne
      simpa [rankBy,eq] using m
    simpa [rankBy,eq,Ne.symm eq] using
      o.trich _ (mem_image_of_mem f hi) _ (mem_image_of_mem f hj) eq
  · intro i hi
    simp [rankBy,(fib (f i)).irrefl i (mem_filter.mpr ⟨hi,rfl⟩)]
  · intro i hi j hj k hk
    by_cases a : f i = f j
    · by_cases b : f j = f k
      · have m := (fib (f k)).trans _ (mem_filter.mpr ⟨hi,a.trans b⟩)
          _ (mem_filter.mpr ⟨hj,b⟩) _ (mem_filter.mpr ⟨hk,rfl⟩)
        simpa [rankBy,a,b] using m
      simp [rankBy,a,b]
    by_cases b : f j = f k
    · have c : f i ≠ f k := by rwa [← b]
      simp [rankBy,b,c]; tauto
    have m := o.trans _ (mem_image_of_mem f hi) _ (mem_image_of_mem f hj) _
      (mem_image_of_mem f hk)
    by_cases c : f i = f k
    · intro e g
      rw [rankBy,if_neg a] at e
      rw [rankBy,if_neg b] at g
      exact False.elim (o.irrefl _ (mem_image_of_mem f hi) (by have := m e g; rwa [← c] at this))
    simpa [rankBy,a,b,c] using m

theorem Ordered.reverse (o : Ordered S lt) : Ordered S (fun i j => lt j i) :=
  ⟨fun i hi j hj ne => (o.trich i hi j hj ne).symm,o.irrefl,
    fun i hi j hj k hk e g => o.trans k hk j hj i hi g e⟩

def numLt (i j : ℕ) := decide (i < j)
theorem Ordered.numbers (S : Finset ℕ) : Ordered S numLt := by
  constructor <;> simp only [numLt,decide_eq_true_eq] <;> intros <;> omega

def phase (lt : V → V → Bool) (x i : V) : ℕ :=
  if i = x then 1 else if lt i x then 0 else 2

theorem Ordered.phase_le (o : Ordered S lt) (hx : x ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (e : lt i j) : phase lt x i ≤ phase lt x j := by
  have m : lt j x → lt i x := o.trans _ hi _ hj _ hx e
  have n := o.irrefl _ hx
  unfold phase; split_ifs <;> grind

namespace Wood

def phaseOf (t : Wood V) (i : V) :=
  phase (t.input (t.own i)).lt (t.ent (t.own i)) i

def armRank (t : Wood V) (a i : V) : ℕ := if t.own i = a then 0 else 1

def inletOrder (t : Wood V) (a : V) : V → V → Bool :=
  rankBy t.up (fun x y => t.lt y x)
    (rankBy t.phaseOf numLt
      (rankBy (t.armRank a) numLt (fun i j => (t.input (t.own i)).lt i j)))

def extended (t : Wood V) (a : V) := appendOrder t.active t.lt (t.inletOrder a)

end Wood

variable {K W : Type*} [Fintype V] [Field K] [Field W] [LinearOrder W]
  [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W} {z : Site V}

namespace Gather
variable (w : Gather I r z t J a b)
include w

theorem tie_rank (hi : i ∈ t.entries J) (hj : j ∈ t.entries J) (e : t.up i = t.up j)
    (g : t.armRank a i = t.armRank a j) : t.own i = t.own j := by
  by_contra n
  have h := w.ties _ (w.inputs hi).1 _ (w.inputs hj).1 n e
  unfold Wood.armRank at g
  split_ifs at g <;> grind

theorem inlet_order : Ordered (t.entries J) (t.inletOrder a) := by
  have h : (t.entries J).image t.up ⊆ t.active := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (w.tree.parent _ (w.sub (w.inputs hx).1)).act
  apply Ordered.byKey _ (w.tree.ord.sub h).reverse
  intro p
  apply Ordered.byKey _ (Ordered.numbers _)
  intro m
  apply Ordered.byKey _ (Ordered.numbers _)
  intro g
  let T := (((t.entries J).filter fun i => t.up i = p).filter
    fun i => t.phaseOf i = m).filter fun i => t.armRank a i = g
  have sub : T ⊆ t.entries J := (filter_subset ..).trans
    ((filter_subset ..).trans (filter_subset ..))
  have own : ∀ i ∈ T, ∀ j ∈ T, t.own i = t.own j := by
    intro i hi j hj
    exact w.tie_rank (sub hi) (sub hj) (by unfold T at hi hj; grind) (by unfold T at hi hj; grind)
  have key : ∀ i ∈ T, ∀ j ∈ T, j ∈ t.inlet (t.own i) := by
    intro i hi j hj
    rw [own i hi j hj]
    exact (w.inputs (sub hj)).2
  have o : ∀ i ∈ T, Ordered (t.inlet (t.own i)) (t.input (t.own i)).lt :=
    fun i hi => w.tree.in_order (w.sub (w.inputs (sub hi)).1)
  change Ordered T _
  constructor
  · intro i hi j hj ne
    have eq := own i hi j hj
    rw [← eq]
    exact (o i hi).trich i (key i hi i hi) j (key i hi j hj) ne
  · intro i hi; exact (o _ hi).irrefl i (key i hi i hi)
  · intro i hi j hj k hk
    rw [← own i hi j hj]
    exact (o i hi).trans i (key i hi i hi) j (key i hi j hj) k (key i hi k hk)

theorem order : Ordered (t.active ∪ t.entries J) (t.extended a) :=
  (w.tree.ord.append w.inlet_order).ord

theorem keys_sub : t.newKeys J a ⊆ t.active ∪ t.entries J :=
  (erase_subset ..).trans (union_subset_union (fun _ h => w.active h) (Subset.refl _))

theorem keys_order : Ordered (t.newKeys J a) (t.extended a) := w.order.sub w.keys_sub

theorem later_order : Later t.active t.lt (t.newKeys J a) (t.extended a) :=
  ⟨w.order.sub (union_subset subset_union_left w.keys_sub),
    (w.tree.ord.append w.inlet_order).old,fun i hi j _ n =>
      by simp [Wood.extended,appendOrder,hi,n]⟩

theorem in_cmp (hi : i ∈ t.entries J) (hj : j ∈ t.entries J) :
    t.extended a i j = t.inletOrder a i j := by
  simp [Wood.extended,appendOrder,w.idle hi,w.idle hj]

theorem out_in (hi : i ∈ t.active) (hj : j ∈ t.entries J) : t.extended a i j := by
  simp [Wood.extended,appendOrder,hi,w.idle hj]

theorem same_in_pos (hk : k ∈ J) (hi : i ∈ t.inlet k) (hj : j ∈ t.inlet k)
    (e : (t.input k).lt i j) : t.extended a i j := by
  have oi := w.tree.own_inlet (w.sub hk) hi
  have oj := w.tree.own_inlet (w.sub hk) hj
  have u := (w.tree.in_order (w.sub hk)).phase_le (w.tree.parent _ (w.sub hk)).entry hi hj e
  rw [w.in_cmp (w.inlet hk hi) (w.inlet hk hj)]
  simp only [Wood.inletOrder,rankBy,Wood.up,Wood.phaseOf,Wood.armRank,oi,oj,ite_true]
  split
  · exact e
  · simp only [numLt,decide_eq_true_eq]; omega

theorem reverse_in (hi : i ∈ t.entries J) (hj : j ∈ t.entries J) (e : t.lt (t.up j) (t.up i)) :
    t.extended a i j := by
  have n : t.up i ≠ t.up j := fun m => w.tree.ord.irrefl _
    (w.tree.parent _ (w.sub (w.inputs hi).1)).act (by rwa [← m] at e)
  rw [w.in_cmp hi hj,Wood.inletOrder,rankBy,if_neg n]; exact e

/-- If the first designated entry is removed, a position before the
other designated entry cannot follow one after the first (or vice versa). -/
theorem tied (hk : k ∈ J) (hh : h ∈ J) (n : k ≠ h) (m : t.par k = t.par h)
    (hi : i ∈ t.inlet k) (hj : j ∈ t.inlet h)
    (ki : i ≠ t.ent a) (hj' : j ≠ t.ent a)
    (e : ¬t.extended a j i) :
    (t.input k).lt i (t.ent k) ∨ (t.input h).lt (t.ent h) j := by
  have v := w.ties _ hk _ hh n m
  have ei := w.tree.own_inlet (w.sub hk) hi
  have ej := w.tree.own_inlet (w.sub hh) hj
  have g : t.up j = t.up i := by rw [Wood.up,Wood.up,ei,ej,m]
  by_contra! p
  have post : 1 ≤ t.phaseOf i := by
    rw [Wood.phaseOf,ei]
    unfold phase; split_ifs <;> grind
  have pre : t.phaseOf j ≤ 1 := by
    rw [Wood.phaseOf,ej,phase]
    by_cases he : j = t.ent h
    · rw [if_pos he]
    have u := ((w.tree.in_order (w.sub hh)).trich j hj _
      (w.tree.parent _ (w.sub hh)).entry he).resolve_right p.2
    rw [if_neg he,if_pos u]; omega
  have gap : t.phaseOf j < t.phaseOf i := by
    rcases v with q|q
    · rw [← q] at ki
      have val : t.phaseOf i = 2 := by rw [Wood.phaseOf,ei,phase,if_neg ki,if_neg p.1]
      omega
    · rw [← q] at hj'; rw [Wood.phaseOf,ej,phase,if_neg hj'] at pre
      rw [Wood.phaseOf,ej,phase,if_neg hj']
      split_ifs at * <;> omega
  apply e
  rw [w.in_cmp (w.inlet hh hj) (w.inlet hk hi),Wood.inletOrder,rankBy,if_pos g,
    rankBy,if_neg gap.ne,numLt,decide_eq_true_eq]; exact gap

end Gather

def Wood.allowed (t : Wood V) (J : Finset V) (a x : V) : Finset V :=
  (t.newKeys J a).filter fun i => ¬t.extended a i x

@[simp,grind =] theorem Wood.mem_allowed :
    i ∈ t.allowed J a x ↔ i ∈ t.newKeys J a ∧ ¬t.extended a i x := mem_filter

namespace Gather

variable (w : Gather I r z t J a b)
include w

theorem self (hx : x ∈ t.newKeys J a) : x ∈ t.allowed J a x :=
  Wood.mem_allowed.mpr ⟨hx,w.keys_order.irrefl _ hx⟩

theorem keys_input (hk : k ∈ J) (hi : i ∈ t.enter r.d k) (m : i ∈ t.newKeys J a) :
    i ∈ t.inlet k := by
  have e := (mem_union.mp (mem_erase.mp m).2).resolve_left
    (fun h => w.tree.entry_not (w.sub hk) hi (w.active h))
  have g := (w.inputs e).2
  rwa [w.tree.owner (w.nodes hk) (Wood.enter_in (w.sub hk) _ hi)] at g

theorem keys_output (hk : k ∈ J) (hi : i ∈ t.exit r.d k) (m : i ∈ t.newKeys J a) :
    i ∈ t.bucket k := by
  have he := w.tree.owner (w.nodes hk) (t.exit_in _ _ hi)
  rcases mem_union.mp (mem_erase.mp m).2 with e|e
  · have g := (w.outputs e).2
    rwa [he] at g
  · have g := (w.inputs e).2
    rw [he] at g
    exact False.elim (disjoint_left.mp (w.tree.parts (w.sub hk)) (w.tree.inlet (w.sub hk) g) hi)

theorem allow_enter (hk : k ∈ J) (hx : x ∈ t.inlet k) (hi : i ∈ t.enter r.d k)
    (e : i ∈ t.allowed J a x) : i ∈ (t.input k).suffix x := by
  have m := Wood.mem_allowed.mp e
  have h := w.keys_input hk hi m.1
  exact Menu.mem_suffix.mpr ⟨h,fun v => m.2 (w.same_in_pos hk h hx v)⟩

theorem allow_exit (hk : k ∈ J) (hx : x ∈ t.bucket k) (hi : i ∈ t.exit r.d k)
    (e : i ∈ t.allowed J a x) : i ∈ (t.output k).suffix x := by
  have m := Wood.mem_allowed.mp e
  have h := w.keys_output hk hi m.1
  refine Menu.mem_suffix.mpr ⟨h,?_⟩
  rw [← (w.tree.loc _ (w.nodes hk)).order _ h _ hx]
  have o := w.later_order.old _ (w.tree.active (w.nodes hk) h) _ (w.tree.active (w.nodes hk) hx)
  rw [← o]; exact m.2

theorem input_only (hx : x ∈ t.entries J) (e : i ∈ t.allowed J a x) : i ∈ t.entries J := by
  obtain ⟨h,n⟩ := Wood.mem_allowed.mp e
  exact (mem_union.mp (mem_erase.mp h).2).resolve_left fun g => n (w.out_in (w.active g) hx)

theorem old_allowed (hx : x ∈ t.active) (hi : i ∈ t.active)
    (e : i ∈ t.allowed J a x) : ¬t.lt i x := by
  rw [← w.later_order.old _ hi _ hx]
  exact (Wood.mem_allowed.mp e).2

theorem input_bound (hx : x ∈ t.entries J) (e : i ∈ t.allowed J a x) :
    ¬t.lt (t.up x) (t.up i) :=
  fun h => (Wood.mem_allowed.mp e).2 (w.reverse_in (w.input_only hx e) hx h)

end Gather
end LDMI

import LDMI.Contact

/-! Tracing active points. A trail records one exit per visited block.
A common exit is cut off on both trails. The resulting first blocks may
still coincide, exactly when the two departures from that block differ. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] {i j k h u v x y b c : V}
  {t : Wood V} {P Q R S T L : Finset V} {lt : V → V → Bool}
set_option linter.unusedSectionVars false

def depth (S : Finset V) (lt : V → V → Bool) (i : V) :=
  (S.filter fun j => lt j i).card

theorem Ordered.depth_lt (a : Ordered S lt) (hx : x ∈ S) (hy : y ∈ S) (e : lt x y) :
    depth S lt x < depth S lt y := by
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨m,n⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,a.trans _ m _ hx _ hy n e⟩
  · intro h
    exact a.irrefl _ hx (mem_filter.mp (h (mem_filter.mpr ⟨hx,e⟩))).2

theorem Ordered.depth_max (a : Ordered S lt) (hx : x ∈ S) : depth S lt x < S.card := by
  apply card_lt_card
  exact ⟨filter_subset ..,fun h => a.irrefl _ hx (mem_filter.mp (h hx)).2⟩

/-- The last point is appended to a path ending at its parent. -/
inductive Trail (t : Wood V) (h : V) : V → Finset V → Prop
  | one (hh : h ∈ t.active) : Trail t h h {h}
  | add {x : V} {P : Finset V} (hx : x ∈ t.active) (seen : t.own x ∈ t.seen)
      (prev : Trail t h (t.up x) P) : Trail t h x (insert x P)

namespace Wood

def climb (t : Wood V) (x : V) : V :=
  if t.own x ∈ t.seen then t.up x else x

def trace (t : Wood V) (n : ℕ) (x : V) : Finset V :=
  (range n).image fun i => t.climb^[i] x

@[simp] theorem trace_succ (t : Wood V) (n : ℕ) (x : V) :
    t.trace (n + 1) x = insert x (t.trace n (t.climb x)) := by
  ext i
  simp only [trace,mem_image,mem_range,mem_insert]
  constructor
  · rintro ⟨j,hj,e⟩
    cases j with
    | zero => exact .inl e.symm
    | succ m => exact .inr ⟨m,by omega,(Function.iterate_succ_apply ..).symm.trans e⟩
  rintro (rfl|⟨m,hm,e⟩)
  · exact ⟨0,by omega,rfl⟩
  exact ⟨m+1,by omega,(Function.iterate_succ_apply ..).trans e⟩

theorem trace_root (t : Wood V) {x : V} (h : t.own x ∉ t.seen) (n : ℕ) :
    t.trace (n + 1) x = {x} := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [trace_succ, show t.climb x = x from if_neg h,ih]; simp

def arc (t : Wood V) (P : Finset V) := P.image t.own
theorem arc_mem (t : Wood V) (hi : i ∈ P) : t.own i ∈ t.arc P := mem_image_of_mem _ hi
theorem arc_sub (t : Wood V) (h : P ⊆ Q) : t.arc P ⊆ t.arc Q := image_mono _ h
@[simp] theorem arc_one (t : Wood V) (h : V) : t.arc {h} = {t.own h} := image_singleton ..
@[simp] theorem arc_more (t : Wood V) (x : V) (P : Finset V) :
    t.arc (insert x P) = insert (t.own x) (t.arc P) := image_insert ..
end Wood

variable [Fintype V] [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]
  {I : Problem V K W} {r : State V K W} {z : Site V}

def Wood.orbit (t : Wood V) (x : V) := t.trace (Fintype.card V) x

namespace Forest
variable (a : Forest I r z t)
include a

theorem trail_aux (hx : x ∈ t.active) (n : ℕ) (d : depth t.active t.lt x < n) :
    ∃ h ∈ t.roots, Trail t h x (t.trace n x) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases hs : t.own x ∈ t.seen
    · have u := a.up_active hx hs
      have e := a.ord.depth_lt u hx (a.earlier hx hs)
      obtain ⟨h,hr,p⟩ := ih u (by omega)
      rw [Wood.trace_succ, show t.climb x = t.up x from if_pos hs]
      exact ⟨h,hr,.add hx hs p⟩
    · have e := a.home hx
      rw [Wood.area_root hs,mem_singleton] at e
      rw [t.trace_root hs]
      exact ⟨x,by rw [e]; exact a.as_root (a.reach hx) hs,.one hx⟩

theorem trail (hx : x ∈ t.active) : ∃ h ∈ t.roots, Trail t h x (t.orbit x) :=
  a.trail_aux hx _ ((a.ord.depth_max hx).trans_le (card_le_univ _))

end Forest

namespace Trail
variable (p : Trail t h x P)
include p

theorem start : h ∈ P := by
  induction p with
  | one => simp
  | add _ _ _ ih => exact mem_insert_of_mem ih

theorem finish : x ∈ P := by cases p <;> simp
theorem act : P ⊆ t.active := by
  induction p with
  | one h => exact singleton_subset_iff.mpr h
  | add e _ _ ih => exact insert_subset e ih
theorem left : h ∈ t.active := p.act p.start
theorem right : x ∈ t.active := p.act p.finish
theorem pred (hi : i ∈ P) (n : i ≠ h) : t.own i ∈ t.seen ∧ t.up i ∈ P := by
  induction p with
  | one => simp_all
  | @add x S hx hs prev ih =>
    rcases mem_insert.mp hi with eq|m
    · subst i; exact ⟨hs,mem_insert_of_mem prev.finish⟩
    exact (ih m).imp_right (mem_insert_of_mem ·)
theorem closed (hi : i ∈ P)
    (h0 : t.own h ∉ t.seen) (e : t.own i ∈ t.seen) : t.up i ∈ P :=
  (p.pred hi (fun he => h0 (he ▸ e))).2

variable (a : Forest I r z t)
include a

theorem last (hi : i ∈ P) (n : i ≠ x) : t.lt i x := by
  induction p with
  | one => simp_all
  | @add y S hy hs prev ih =>
    have g := (mem_insert.mp hi).resolve_left n
    have e := a.earlier hy hs
    by_cases eq : i = t.up y
    · subst i; exact e
    exact a.ord.trans _ (prev.act g) _ prev.right _ hy (ih g eq) e

omit p in
theorem new_end (p : Trail t h (t.up x) P) (_hx : x ∈ t.active)
    (hs : t.own x ∈ t.seen) : t.own x ∉ t.arc P := by
  intro u
  obtain ⟨i,hi,g⟩ := mem_image.mp u
  have m : t.own i ∈ t.seen := by rw [g]; exact hs
  have e := a.earlier (p.act hi) m
  have eq : t.up i = t.up x := by rw [Wood.up,Wood.up,g]
  rw [eq] at e
  have n : i ≠ t.up x := fun he => a.ord.irrefl _ p.right (he ▸ e)
  exact a.ord.asymm p.right (p.act hi) e (p.last a hi n)

theorem inj (hi : i ∈ P) (hj : j ∈ P) (e : t.own i = t.own j) : i = j := by
  induction p with
  | one => grind
  | @add y S hy hs prev ih =>
    have g := prev.new_end a hy hs
    rcases mem_insert.mp hi with m|m <;> rcases mem_insert.mp hj with n|n
    · exact m.trans n.symm
    · subst i; exact False.elim (g (e.symm ▸ t.arc_mem n))
    · subst j; exact False.elim (g (e ▸ t.arc_mem m))
    · exact ih m n

theorem first (hi : i ∈ P) (n : i ≠ h) : t.lt h i := by
  induction p with
  | one => simp_all
  | @add y S hy hs prev ih =>
    rcases mem_insert.mp hi with eq|m
    · subst i
      exact (Trail.add hy hs prev).last a (mem_insert_of_mem prev.start) (Ne.symm n)
    exact ih m

theorem seen (e : t.own h ∈ t.seen) : t.arc P ⊆ t.seen := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  by_cases eq : i = h
  · subst i; exact e
  exact (p.pred hi eq).1

end Trail
end LDMI

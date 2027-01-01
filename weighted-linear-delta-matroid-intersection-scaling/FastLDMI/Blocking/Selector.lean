import FastLDMI.Blocking.Pendant

/-!
Split a stage into a shared entrance and one or more exits. Each of
these positions owns a private mate. The mate of an exit has exactly
one contact, with the private mate of the corresponding entrance.
Consequently every chosen entrance forces exactly one actual exit.
-/

namespace FastLDMI.Blocking
open LDMI Finset Layers

structure Selector (U : Type) where
  X : Finset U
  Y : Finset U
  head : U → U

namespace Selector

variable {U V K : Type} [Field K] [DecidableEq U] {q : Selector U}
    {R : Records U K} {rows : U → Word V K} {i j x y : U} {P S T : Finset U}

def base (q : Selector U) := q.X ∪ q.Y
def quad (q : Selector U) (m : U → U) := q.base ∪ q.base.image m

structure Map (q : Selector U) (R : Records U K) (rows : U → Word V K) : Prop where
  disjoint : Disjoint q.X q.Y
  inX : ∀ ⦃y⦄, y ∈ q.Y → q.head y ∈ q.X
  partition : R.E = q.quad R.m
  privateSlot : ∀ ⦃i⦄, i ∈ q.base → R.m i ∉ q.base
  hidden : ∀ ⦃i⦄, i ∈ q.base → rows (R.m i) = none
  exit : ∀ ⦃y⦄, y ∈ q.Y → ∀ j, Edge R.A (R.m y) j ↔ j = R.m (q.head y)
  entrance : ∀ ⦃x⦄, x ∈ q.X → ∀ j, Edge R.A (R.m x) j →
    ∃ y ∈ q.Y, q.head y = x ∧ j = R.m y

def Selected (q : Selector U) (P : Finset U) :=
  Relabel (P ∩ q.Y) (P ∩ q.X) q.head

def Private (q : Selector U) (m : U → U) (P S : Finset U) :=
  ∀ i ∈ q.base, m i ∈ S ↔ i ∈ P

theorem left (e : i ∈ q.X) : i ∈ q.base := mem_union_left _ e
theorem right (e : i ∈ q.Y) : i ∈ q.base := mem_union_right _ e
theorem Map.sub (r : q.Map R rows) : q.base ⊆ R.E :=
  r.partition.symm ▸ (subset_union_left (s₂ := q.base.image R.m))

theorem Map.invol (r : q.Map R rows) (e : i ∈ q.base) : R.m (R.m i) = i :=
  R.paired.inv (r.sub e)

theorem Map.inj (r : q.Map R rows) (hi : i ∈ q.base) (hj : j ∈ q.base)
    (e : R.m i = R.m j) : i = j := by
  rw [← r.invol hi,e,r.invol hj]

theorem Map.presence (r : q.Map R rows) (p : Paired R.m P) (e : i ∈ q.base) :
    R.m i ∈ P ↔ i ∈ P :=
  ⟨fun m => by simpa [r.invol e] using p.mem m,fun m => p.mem m⟩

theorem Map.screen (r : q.Map R rows) (p : Paired R.m P) (d : Disjoint T R.E) :
    q.Private R.m P (T ∪ P) := by
  intro i hi
  have e := disjoint_right.mp d (R.paired.mem (r.sub hi))
  simp [e,r.presence p hi]

theorem Map.split (r : q.Map R rows) (p : Paired R.m P) (sub : P ⊆ R.E) :
    P = (P ∩ q.base) ∪ (P ∩ q.base).image R.m := by
  ext i
  constructor
  · intro hi
    have m := sub hi
    rw [r.partition,quad] at m
    rcases mem_union.mp m with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,h⟩)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_union_right _ (mem_image_of_mem _ (mem_inter.mpr ⟨(r.presence p hj).mp hi,hj⟩))
  intro hi
  rcases mem_union.mp hi with h|h
  · exact (mem_inter.mp h).1
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact p.mem (mem_inter.mp hj).1

theorem Map.count (r : q.Map R rows) (p : Paired R.m P) (sub : P ⊆ R.E)
    (c : q.Selected P) : P.card = 4*(P ∩ q.X).card := by
  have f : Disjoint (P ∩ q.base) ((P ∩ q.base).image R.m) := by
    rw [disjoint_left]
    intro i hi e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    exact r.privateSlot (mem_inter.mp hj).2 (mem_inter.mp hi).2
  have e : (P ∩ q.base).card = (P ∩ q.X).card + (P ∩ q.Y).card := by
    rw [base,inter_union_distrib_left]
    exact card_union_of_disjoint (r.disjoint.mono inter_subset_right inter_subset_right)
  have y := Relabel.size c
  have x := congrArg card (r.split p sub)
  rw [card_union_of_disjoint f,card_image_of_injOn
    (fun _ hi _ hj h => r.inj (mem_inter.mp hi).2 (mem_inter.mp hj).2 h)] at x
  omega

variable [Fintype U] [DecidableEq V] [Fintype V] {z : Option (V → K)}

omit [Fintype U] [Fintype V] in
theorem Map.silent (r : q.Map R rows) (e : i ∈ q.base) :
    values rows (R.m i) = 0 := by rw [values,r.hidden e,Word.decode]

theorem Map.select (r : q.Map R rows) (b : q.Private R.m P S)
    (h : Observes R.A (values rows) S z) : q.Selected P where
  mem y hy := by
    obtain ⟨py,ey⟩ := mem_inter.mp hy
    have k := r.inX ey
    obtain ⟨j,hj,f⟩ := h.row R.alt ((b _ (right ey)).mpr py) (r.silent (right ey))
    rw [(r.exit ey _).mp f] at hj
    exact mem_inter.mpr ⟨(b _ (left k)).mp hj,k⟩
  inj i j hi hj e := by
    obtain ⟨pi,ei⟩ := mem_inter.mp hi
    obtain ⟨pj,ej⟩ := mem_inter.mp hj
    exact r.inj (right ei) (right ej)
      (h.exclusive R.alt ((b _ (right ei)).mpr pi) ((b _ (right ej)).mpr pj)
        (r.silent (right ei)) (r.silent (right ej))
        (fun _ _ => (r.exit ei _).mp) (fun _ _ v => by rw [e]; exact (r.exit ej _).mp v))
  onto x hx := by
    obtain ⟨px,ex⟩ := mem_inter.mp hx
    obtain ⟨j,hj,f⟩ := h.row R.alt ((b _ (left ex)).mpr px) (r.silent (left ex))
    obtain ⟨y,ey,k,rfl⟩ := r.entrance ex _ f
    exact ⟨y,mem_inter.mpr ⟨(b _ (right ey)).mp hj,ey⟩,k⟩

end Selector
end FastLDMI.Blocking

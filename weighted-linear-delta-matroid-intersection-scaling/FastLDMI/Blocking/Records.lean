import FastLDMI.Blocking.Four

/-!
A graded table of records. The mate involution acts only on the
record positions. A start can be any other position. With the two
outer positions exposed, the regularity test is exactly the graph
propagation rule in (B5).
-/

namespace FastLDMI.Blocking
open LDMI Root Finset

structure Records (U K : Type) [Field K] where
  A : Mat U K
  D : ℤ
  g : U → ℤ
  m : U → U
  E : Finset U
  alt : Alt A
  contact : ∀ {i j}, Edge A i j → g i + g j = D
  paired : Paired m E
  record : ∀ {i}, i ∈ E → g i + g (m i) = D+1

namespace Records

variable {U K : Type} [Field K] {R : Records U K} {t : ℤ}
  {P Q : Finset U} {i j x y : U}

structure Group (R : Records U K) (t : ℤ) (P : Finset U) : Prop where
  sub : P ⊆ R.E
  pairs : Paired R.m P
  level : ∀ ⦃i⦄, i ∈ P → R.g i ≤ t

theorem Group.low (h : R.Group t P) (hi : i ∈ P) : R.D+1-t ≤ R.g i := by
  have p := R.record (h.sub hi)
  have z := h.level (h.pairs.mem hi)
  omega

theorem Group.mate (h : R.Group t P) (hi : i ∈ P) (gi : R.g i = t) :
    R.g (R.m i) = R.D+1-t := by
  have p := R.record (h.sub hi)
  omega

theorem Group.raise (h : R.Group t P) {u : ℤ} (hu : t ≤ u) : R.Group u P :=
  ⟨h.sub,h.pairs,fun _ hi => (h.level hi).trans hu⟩

theorem empty (R : Records U K) (t : ℤ) : R.Group t ∅ :=
  ⟨empty_subset _,Paired.empty _,by simp⟩

theorem graded (R : Records U K) (P : Finset U) : Graded R.A P R.D R.g :=
  fun _ _ _ _ => R.contact

theorem zero (R : Records U K) (ne : R.g i + R.g j ≠ R.D) : R.A i j = 0 :=
  not_ne_iff.mp fun e => ne (R.contact e)

variable [DecidableEq U]

omit [DecidableEq U] in
theorem Group.sum (h : R.Group t P) : ∑ i ∈ P, centre R.D R.g i = (P.card:ℤ) :=
  record_sum h.pairs fun _ hi => R.record (h.sub hi)

theorem Group.add (h : R.Group t P) (hi : i ∈ R.E)
    (inside : R.D+1-t ≤ R.g i) (le : R.g i ≤ t) : R.Group t ({i,R.m i} ∪ P) := by
  have eq := R.record hi
  constructor
  · exact union_subset (by have := R.paired.mem hi; intro a ha; grind) h.sub
  · exact (R.paired.pair hi).union h.pairs
  · intro j hj
    rcases mem_union.mp hj with mk|mk
    · simp at mk
      rcases mk with rfl|rfl <;> omega
    exact h.level mk

theorem Group.remove (h : R.Group t P) (hi : i ∈ P) : R.Group t (P \ {i,R.m i}) :=
  ⟨sdiff_subset.trans h.sub,h.pairs.remove hi,fun _ hj => h.level (sdiff_subset hj)⟩

theorem Group.union (h : R.Group t P) (k : R.Group t Q) : R.Group t (P ∪ Q) :=
  ⟨union_subset h.sub k.sub,h.pairs.union k.pairs,
    fun _ hi => (mem_union.mp hi).elim (fun e => h.level e) (fun e => k.level e)⟩

def packet (R : Records U K) (x y : U) (P : Finset U) :=
  {x,R.m x} ∪ ({y,R.m y} ∪ P)

structure Gold (R : Records U K) [Fintype U] (t : ℤ) (x y : U) (P : Finset U) : Prop where
  group : R.Group t P
  left : x ∈ P
  right : y ∈ P
  xlevel : R.g x = t
  ylevel : R.g y = t
  ne : x ≠ y
  reg : Reg R.A (P \ {x,y})

variable [Fintype U]

theorem Gold.other (h : R.Gold t x y P) (hi : i ∈ P \ {x,y}) : R.g i < t := by
  obtain ⟨j,hj,e⟩ := h.reg.row R.alt hi
  have z := R.contact e
  have lo := h.group.low (sdiff_subset hj)
  omega

theorem Gold.high (h : R.Gold t x y P) : R.D+1 ≤ 2*t := by
  have lo := h.group.low h.left
  have := h.xlevel
  omega

theorem Gold.reverse (h : R.Gold t x y P) : R.Gold t y x P where
  group := h.group
  left := h.right
  right := h.left
  xlevel := h.ylevel
  ylevel := h.xlevel
  ne := h.ne.symm
  reg := by rw [pair_comm]; exact h.reg

theorem Gold.odd (h : R.Gold t x y P) (eq : 2*t = R.D+1) :
    R.m x = y ∧ P = {x,y} := by
  have sub : P ⊆ {x,y} := by
    intro i hi
    by_contra out
    have up := h.other (mem_sdiff.mpr ⟨hi,out⟩)
    have lo := h.group.low hi
    omega
  have e := sub (h.group.pairs.mem h.left)
  simp only [mem_insert,mem_singleton] at e
  exact ⟨e.resolve_left (h.group.pairs.ne h.left),Subset.antisymm sub (by have := h.left; have := h.right; intro a ha; grind)⟩

theorem gold_odd (hi : i ∈ R.E) (gi : R.g i = t) (eq : 2*t = R.D+1) :
    R.Gold t i (R.m i) {i,R.m i} := by
  have c := R.record hi
  have group := (R.empty t).add hi (by omega) (by omega)
  rw [union_empty] at group
  exact ⟨group,by simp,by simp,gi,by omega,(R.paired.ne hi).symm,by simp⟩

theorem Gold.strict (h : R.Gold t x y P) (gt : R.D+1 < 2*t) :
    ∃ Q, R.Group (t-1) Q ∧ P = R.packet x y Q ∧
      Reg R.A (insert (R.m x) (insert (R.m y) Q)) := by
  have ex := h.group.mate h.left h.xlevel
  have ey := h.group.mate h.right h.ylevel
  have hx := h.xlevel
  have hy := h.ylevel
  have ne := h.ne
  have lx := h.left
  have ly := h.right
  have xx : R.m x ≠ x := by intro he; rw [he] at ex; omega
  have xy : R.m x ≠ y := by intro he; rw [he] at ex; omega
  have yx : R.m y ≠ x := by intro he; rw [he] at ey; omega
  have yy : R.m y ≠ y := by intro he; rw [he] at ey; omega
  have mx := h.group.pairs.mem lx
  have my := h.group.pairs.mem ly
  let Q := (P \ {x,R.m x}) \ {y,R.m y}
  have k := (h.group.remove lx).remove (show y ∈ _ from by grind)
  have u : R.Group (t-1) Q := by
    refine ⟨k.sub,k.pairs,?_⟩
    intro i hi
    have hi' : i ∈ P \ {x,y} := by unfold Q at hi; grind
    have z := h.other hi'
    omega
  have left : P = R.packet x y Q := by unfold packet Q; ext; grind
  have right : P \ {x,y} = insert (R.m x) (insert (R.m y) Q) := by unfold Q; ext; grind
  exact ⟨Q,u,left,right ▸ h.reg⟩

theorem gold_strict (hi : i ∈ R.E) (hj : j ∈ R.E)
    (gi : R.g i = t) (gj : R.g j = t) (ne : i ≠ j) (gt : R.D+1 < 2*t)
    (h : R.Group (t-1) Q) (reg : Reg R.A (insert (R.m i) (insert (R.m j) Q))) :
    R.Gold t i j (R.packet i j Q) := by
  have mi := R.record hi
  have mj := R.record hj
  have gr := ((h.raise (u := t) (by omega)).add hj (by omega) gj.le).add hi (by omega) gi.le
  refine ⟨gr,by simp [packet],by simp [packet],gi,gj,ne,?_⟩
  have xx : R.m i ≠ i := by intro he; rw [he] at mi; omega
  have xy : R.m i ≠ j := by intro he; rw [he] at mi; omega
  have yx : R.m j ≠ i := by intro he; rw [he] at mj; omega
  have yy : R.m j ≠ j := by intro he; rw [he] at mj; omega
  have nx : i ∉ Q := fun h' => by have := h.level h'; omega
  have ny : j ∉ Q := fun h' => by have := h.level h'; omega
  rw [show R.packet i j Q \ {i,j} = insert (R.m i) (insert (R.m j) Q) from by
    unfold packet; ext; grind]
  exact reg

end Records
end FastLDMI.Blocking

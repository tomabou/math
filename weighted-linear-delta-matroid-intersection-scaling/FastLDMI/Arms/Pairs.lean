import FastLDMI.Arms.Minor

/-! # Ordinary pairs as stars having exactly one arm -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar Polar.Port

variable {V K : Type} {h : V → V} {s t : Finset V} {i j : V}

structure Binary (h : V → V) : Prop where
  fix : ∀ i, h (h i) = h i
  other : ∀ i, ∃! j, h j = h i ∧ h j ≠ j

def Whole (h : V → V) (s : Finset V) := ∀ i ∈ s, ∀ j, h j = h i → j ∈ s

theorem Whole.atHead (a : Whole h s) (b : Binary h) (n : i ∈ s) : h i ∈ s :=
  a i n _ (b.fix _)

theorem Whole.univ (h : V → V) [Fintype V] : Whole h (Finset.univ : Finset V) :=
  fun _ _ _ _ => mem_univ _

theorem Whole.empty (h : V → V) : Whole h ∅ :=
  fun _ m => (notMem_empty _ m).elim

variable [DecidableEq V]

omit [DecidableEq V] in
theorem Binary.arm_eq (b : Binary h) (a : h i ≠ i) (c : h j ≠ j) (e : h j = h i) :
    j = i := (b.other i).unique ⟨e,c⟩ ⟨rfl,a⟩

theorem Binary.whole (b : Binary h) (m : Distinct h s) : Whole h (spread h s) := by
  have step (x) (n : x ∈ s) (j) (a : h j = h x) : j ∈ spread h s := by
    apply spread_mem.mpr
    by_cases f : h j = j
    · exact Or.inl ⟨x,n,a.symm.trans f⟩
    have g : h x ≠ x := fun e => (distinct_iff.mp m).2 _ n (by rwa [e])
    exact .inr ((b.arm_eq g f a).symm ▸ n)
  intro i k j e
  rcases spread_mem.mp k with ⟨x,n,rfl⟩|n
  · exact step x n j (e.trans (b.fix _))
  exact step i n j e

theorem Whole.packed (m : Whole h s) (b : Binary h) :
    ∃ d, Distinct h d ∧ spread h d = s := by
  let d := s.filter fun x => h x ≠ x
  have dm (x) : x ∈ d ↔ x ∈ s ∧ h x ≠ x := mem_filter
  refine ⟨d,distinct_iff.mpr ⟨?_,?_⟩,?_⟩
  · intro x u y v e
    exact b.arm_eq ((dm _).mp v).2 ((dm _).mp u).2 e
  · intro x _ n; exact ((dm _).mp n).2 (b.fix _)
  ext i
  rw [spread_mem]
  constructor
  · rintro (⟨j,w,rfl⟩|n)
    · exact m.atHead b ((dm _).mp w).1
    exact ((dm _).mp n).1
  intro n
  by_cases a : h i = i
  · obtain ⟨j,⟨e,g⟩,_⟩ := b.other i
    exact .inl ⟨j,(dm j).mpr ⟨m _ n _ e,g⟩,e.trans a⟩
  exact .inr ((dm i).mpr ⟨n,a⟩)

theorem Whole.even (m : Whole h s) (b : Binary h) : s.card % 2 = 0 := by
  obtain ⟨d,w,rfl⟩ := m.packed b
  exact w.even

theorem Whole.join (a : Whole h s) (b : Whole h t) : Whole h (s ∪ t) := by
  intro i m j e
  exact mem_union.mpr ((mem_union.mp m).imp (fun n => a i n j e) (fun n => b i n j e))

theorem Whole.meet (a : Whole h s) (b : Whole h t) : Whole h (s ∩ t) := by
  intro i m j e
  exact mem_inter.mpr ⟨a _ (mem_inter.mp m).1 _ e,b _ (mem_inter.mp m).2 _ e⟩

theorem Whole.diff (a : Whole h s) (b : Whole h t) : Whole h (s \ t) := by
  intro i m j e
  exact mem_sdiff.mpr ⟨a _ (mem_sdiff.mp m).1 _ e,
    fun n => (mem_sdiff.mp m).2 (b _ n _ e.symm)⟩

variable [Fintype V] [Field K] {B : Matrix V V K}

structure Clean (h : V → V) (B : Matrix V V K) (s : Finset V) : Prop where
  binary : Binary h
  alt : Alt B
  whole : Whole h s
  none : ∀ t, t ⊆ s → Whole h t → Reg B t → t = ∅

omit [DecidableEq V] in
theorem Clean.restrict (a : Clean h B s) (n : t ⊆ s) (m : Whole h t) : Clean h B t :=
  ⟨a.binary,a.alt,m,fun u w => a.none u (w.trans n)⟩

theorem Clean.broken (a : Clean h B s) (n : t ⊆ s) (m : Whole h t)
    (x : t.Nonempty) : Broken B t :=
  ⟨a.alt,m.even a.binary,fun y => x.ne_empty (a.none _ n m y)⟩

def hit (h : V → V) (B : Matrix V V K) (s : Finset V) (f r : V → K) :=
  ∃ t ⊆ s, Whole h t ∧ KernelTest B t f r

omit [DecidableEq V] in
theorem nonempty_of_test {f r : V → K} (a : KernelTest B s f r) : s.Nonempty := by
  by_contra! n
  rw [n] at a
  exact one_ne_zero (a 0 1 0 (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _)
    (fun i m => (notMem_empty _ m).elim)).2.1

theorem Binary.pass (b : Binary h) (B : Matrix V V K) (f r : V → K) :
    Star.Pass h B f r ↔ hit h B univ f r := by
  rw [Port.pass_iff]
  constructor
  · rintro ⟨d,e,m⟩
    exact ⟨_,subset_univ _,b.whole e,m⟩
  rintro ⟨s,_,w,m⟩
  obtain ⟨d,e,rfl⟩ := w.packed b
  exact ⟨d,e,m⟩

end FastLDMI.Arms

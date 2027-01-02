import NR15.DP.Branches

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


/-- A compressed name table. An id is meaningful on its domain.
The table is canonical on every class, independent of the order of unions. -/
structure Heads (V : Finset ℕ) (r : ℕ → ℕ) : Prop where
  mem : ∀ i ∈ V, r i ∈ V
  fixed : ∀ i ∈ V, r (r i) = r i
  low : ∀ i ∈ V, r i ≤ i

def cell (V : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) :=
  V.filter (fun j => r j = r i)

def leaders (V : Finset ℕ) (r : ℕ → ℕ) := V.image r

def Coarsens (V : Finset ℕ) (r s : ℕ → ℕ) :=
  ∀ i ∈ V, ∀ j ∈ V, r i = r j → s i = s j

/-- All live classes are genuine rank-one cuts, possibly finer
than the mathematical relation Miss. -/
structure Classes (R V : Finset ℕ) (A : Columns F) (r : ℕ → ℕ) : Prop
    extends Heads V r where
  value : ∀ i ∈ V, ∃ t, Line R (cell V r i) (A (r i)) (A i) t

variable {r s u : ℕ → ℕ}

theorem mem_cell : j ∈ cell V r i ↔ j ∈ V ∧ r j = r i := mem_filter

theorem Heads.leaders_iff (p : Heads V r) :
    j ∈ leaders V r ↔ j ∈ V ∧ r j = j := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact ⟨p.mem k hk,p.fixed k hk⟩
  exact fun h => mem_image.mpr ⟨j,h.1,h.2⟩

theorem Heads.id (V : Finset ℕ) : Heads V id :=
  ⟨fun _ h => h,fun _ _ => rfl,fun _ _ => le_rfl⟩

theorem Classes.id (R V : Finset ℕ) (A : Columns F) : Classes R V A id :=
  ⟨Heads.id _,fun _ _ => ⟨1,.refl _ _ _⟩⟩

theorem Heads.self_mem (_p : Heads V r) (hi : i ∈ V) :
    r i ∈ leaders V r := mem_image_of_mem _ hi

theorem Heads.small (p : Heads V r) (h : j ∈ cell V r i) : r i ≤ j :=
  (mem_cell.mp h).2 ▸ p.low _ (mem_cell.mp h).1

theorem Coarsens.apply (h : Coarsens V r s) (p : Heads V r) (hi : i ∈ V) :
    s (r i) = s i := h _ (p.mem _ hi) _ hi (p.fixed _ hi)

theorem Coarsens.sub (h : Coarsens V r s) (p : Heads V r) (q : Heads V s) :
    leaders V s ⊆ leaders V r := by
  intro i hi
  obtain ⟨v,f⟩ := q.leaders_iff.mp hi
  exact p.leaders_iff.mpr ⟨v,le_antisymm (p.low i v) (by
    have t := q.low _ (p.mem _ v)
    rwa [h.apply p v,f] at t)⟩

theorem Coarsens.trans (h : Coarsens V r s) (k : Coarsens V s u) :
    Coarsens V r u := fun _ hi _ hj t => k _ hi _ hj (h _ hi _ hj t)

theorem Classes.group (q : Classes R V A r) (g : Open R V A) (_hi : i ∈ V) :
    ∃ C : Cut V R A, C.part = cell V r i ∧ C.out = A (r i) := by
  have a : cell V r i ⊆ V := fun _ h => (mem_cell.mp h).1
  have b : ∀ j, ∃ x, j ∈ cell V r i → Line R (cell V r i) (A (r i)) (A j) x := by
    intro j
    by_cases h : j ∈ cell V r i
    · obtain ⟨t,w⟩ := q.value _ (a h)
      have hr := (mem_cell.mp h).2
      simp only [cell,hr] at w ⊢
      exact ⟨t,fun _ => w⟩
    exact ⟨0,fun k => False.elim (h k)⟩
  choose f y using b
  exact ⟨⟨_,_,f,a,a.trans g.sub,fun j hj => y j hj⟩,rfl,rfl⟩

theorem Classes.connect (q : Classes R V A r) (g : Open R V A) (hi : i ∈ V)
    (hj : j ∈ V) (w : r i = r j) : Miss R V A (A i) (A j) := by
  obtain ⟨C,e,_⟩ := q.group g hi
  exact ⟨C,C.member (by rw [e]; exact mem_cell.mpr ⟨hi,rfl⟩),
    C.member (by rw [e]; exact mem_cell.mpr ⟨hj,w.symm⟩)⟩


end NR15.DP

import NR15.DP.Recover

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


/-- In a failed call all newly touched representatives must join one class.
In a successful call every touched position must disappear. -/
structure Charges (R V : Finset ℕ) (A : Columns F) (a b : Col F)
    (D : Finset ℕ) : Prop where
  sub : D ⊆ V
  fail : Miss R V A a b → ∀ j ∈ D, Miss R V A a (A j)
  win : ∀ P, Best R (Pair V A a b) P → ∀ j ∈ D, ¬Reach R V A a b P j

theorem Best.live (h : Best R (Pair V A a b) P) : Present R a :=
  by_contra fun w => h.ok.nonzero (fun _ hj => not_present.mp w _ (h.sub hj))

variable {C : Cut V R A}
theorem Charges.empty : Charges R V A a b ∅ :=
  ⟨empty_subset _,by simp,by simp⟩

theorem Charges.weaken (h : Charges R V A a b D) (k : E ⊆ D) :
    Charges R V A a b E :=
  ⟨k.trans h.sub,fun u j hj => h.fail u j (k hj),fun P g j hj => h.win P g j (k hj)⟩

theorem Charges.join (h : Charges R V A a b D) (k : Charges R V A a b E) :
    Charges R V A a b (D ∪ E) := by
  refine ⟨union_subset h.sub k.sub,?_,?_⟩
  · intro m j hj
    exact (mem_union.mp hj).elim (h.fail m j) (k.fail m j)
  intro P w j hj
  exact (mem_union.mp hj).elim (h.win P w j) (k.win P w j)

theorem Charges.touch (hi : i ∈ V) (m : Miss R V A a (A i)) :
    Charges R V A a b {i} := by
  refine ⟨singleton_subset_iff.mpr hi,?_,?_⟩
  · intro _ j hj
    rw [mem_singleton.mp hj]
    exact m
  intro P h j hj
  rw [mem_singleton.mp hj]
  exact m.dies hi h.ok h.sub

theorem Charges.swap (h : Charges R V A a b D) (g : Open R V A)
    (v : Present R a) : Charges R V A b a D :=
  ⟨h.sub,fun m j hj => m.trans g v (h.fail m.swap j hj),
    fun P k j hj r => h.win P k.swap j hj (r.map fun _ _ _ p => p.swap)⟩

theorem Charges.unsub (h : Charges R V A a (b - t • a) D) :
    Charges R V A a b D := by
  refine ⟨h.sub,?_,?_⟩
  · rintro ⟨C,v,w⟩
    exact h.fail ⟨C,v,w.sub v t⟩
  intro P k j hj r
  exact h.win P (k.transfer fun _ _ => (pair_sub _).symm) j hj (r.map fun _ _ _ p => p.sub t)

theorem Charges.change (h : Charges R V A a b D) (g : Open R V A)
    (v : Present R a) (w : Present R c) (u : Miss R V A a c)
    (e : SameOutside R V A a b d) : Charges R V A c d D := by
  refine ⟨h.sub,?_,?_⟩
  · intro m j hj
    exact u.swap.trans g v (h.fail ((e.miss g v).mpr (u.trans g w m)) _ hj)
  intro P k j hj r
  have ne : ¬Miss R V A a b := fun z => (u.swap.trans g v
    ((e.miss g v).mp z)).fail k.sub k.ok
  rcases compare_all g.dag g.live g.first a b with f|⟨Q,l⟩
  · exact ne f
  have ex : ∀ i ∈ R, i ∉ (g.fullCut v).part → b i = d i :=
    fun _ hi ni => e _ hi (by rwa [← g.part v])
  have s := (l.switch g (g.tag v) k ((g.full_tag v).mpr u) ex).2
  exact h.win Q l j hj (mem_living.mp (by rw [s]; exact mem_living.mpr r))

theorem Charges.zero (h : Charges R V A a b D) (g : Open R V A)
    (v : Present R a) (e : SameOutside R V A a b c) :
    Charges R V A a c D := h.change g v v (.refl ..) e


end NR15.DP

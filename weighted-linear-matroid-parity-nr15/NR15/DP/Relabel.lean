import NR15.DP.Leaders

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


variable {r s u : ℕ → ℕ} {B Y : Columns F}

def Partition (V : Finset ℕ) (r s : ℕ → ℕ) :=
  ∀ i ∈ V, ∀ j ∈ V, r i = r j ↔ s i = s j

def Cuts (R V : Finset ℕ) (A : Columns F) (r : ℕ → ℕ) :=
  ∀ i ∈ V, ∃ C : Cut V R A, C.part = cell V r i

theorem Partition.cell (p : Partition V r s) (hi : i ∈ V) :
    DP.cell V r i = DP.cell V s i := by
  ext j
  exact mem_cell.trans ((and_congr_right fun hj => p _ hj _ hi).trans mem_cell.symm)

theorem Partition.inj (p : Partition V r s) (q : Heads V s) :
    Set.InjOn r (leaders V s) := by
  intro i hi j hj eq
  obtain ⟨v,x⟩ := q.leaders_iff.mp hi
  obtain ⟨w,y⟩ := q.leaders_iff.mp hj
  exact x.symm.trans (((p _ v _ w).mp eq).trans y)

theorem Cuts.classes (p : Cuts R V A r) (g : Open R V A)
    (k : Partition V r s) (q : Heads V s) : Classes R V A s := by
  refine ⟨q,?_⟩
  intro i hi
  obtain ⟨C,e⟩ := p i hi
  rw [k.cell hi] at e
  have hm : s i ∈ C.part := by rw [e]; exact mem_cell.mpr ⟨q.mem i hi,q.fixed _ hi⟩
  have hx : i ∈ C.part := by rw [e]; exact mem_cell.mpr ⟨hi,rfl⟩
  obtain ⟨j,hj,w⟩ := g.live _ (q.mem _ hi)
  have nj : j ∉ C.part := fun h => w (g.dag _ (q.mem _ hi) _ hj (q.small (e ▸ h)))
  have nz : C.weight (s i) ≠ 0 := fun t => w (by rw [C.rank _ hm _ hj nj,t,zero_mul])
  rw [← e]
  exact ⟨_, (C.rank _ hx).comp ((C.rank _ hm).inv nz)⟩

theorem Classes.cuts (p : Classes R V A r) (g : Open R V A) : Cuts R V A r := by
  intro i hi
  obtain ⟨C,h,_⟩ := p.group g hi
  exact ⟨C,h⟩

theorem Cut.restrict (C : Cut V R A) (sub : S ⊆ R) (eq : ∀ j ∈ C.part ∩ S,
    ∀ k ∈ S, B j k = A j k) : ∃ U : Cut (V ∩ S) S B, U.part = C.part ∩ S := by
  refine ⟨⟨_,C.out,C.weight,inter_subset_inter C.sub (Subset.refl S),
    inter_subset_right,?_⟩,rfl⟩
  exact fun j hj k hk nk => (eq _ hj _ hk).trans
    (C.rank _ (mem_inter.mp hj).1 _ (sub hk) fun h => nk (mem_inter.mpr ⟨h,hk⟩))

theorem cell_inter (V S : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) :
    cell (V ∩ S) r i = cell V r i ∩ S := by
  ext j
  simp only [mem_cell,mem_inter]
  exact and_assoc.trans ((and_congr_right fun _ => and_comm).trans and_assoc.symm)

theorem Cuts.residual (p : Cuts R V A r) (h : Pair V A a b P) (pr : P ⊆ R)
    (sr : S ⊆ R) (q : ∀ i ∈ S, Project V A a b P i (Y i))
    (w : ∀ i ∈ V ∩ S, ∀ j ∈ S, B i j = act P j (Y j) (A i)) :
    Cuts S (V ∩ S) B r := by
  intro i hi
  obtain ⟨C,e⟩ := p _ (mem_inter.mp hi).1
  obtain ⟨U,m,_⟩ := Cut.after h pr C sr Y q
  refine ⟨⟨_,U.out,U.weight,U.sub,U.rows,?_⟩,m.trans
    ((congrArg (· ∩ S) e).trans (cell_inter ..).symm)⟩
  exact fun j hj k hk nk => (w _ (U.sub hj) k hk).trans (U.rank _ hj _ hk nk)

/-- The newly opened suffix has zero entries in old columns. -/
theorem Cuts.append (p : Cuts R V A r) (sub : V ⊆ S)
    (old : ∀ i ∈ V, cell S s i = cell V r i)
    (new : ∀ i ∈ S, i ∉ V → cell S s i = {i})
    (q : S ⊆ D) (e : ∀ j ∈ V, ∀ k ∈ D, B j k = if k ∈ R then A j k else 0) :
    Cuts D S B s := by
  intro i hi
  by_cases hv : i ∈ V
  · obtain ⟨C,w⟩ := p i hv
    refine ⟨⟨_,fun k => if k ∈ R then C.out k else 0,C.weight,
      C.sub.trans sub,(C.sub.trans sub).trans q,?_⟩,w.trans (old _ hv).symm⟩
    intro j hj k hk nk
    rw [e j (C.sub hj) k hk]
    dsimp only
    split
    · exact C.rank _ hj k (by assumption) nk
    rw [mul_zero]
  obtain ⟨C,_,k⟩ := (Cut.single S D B (B i)).add hi (q hi) (Cut.single_tag _ _ _ _)
  exact ⟨C,k.trans (new i hi hv).symm⟩


end NR15.DP

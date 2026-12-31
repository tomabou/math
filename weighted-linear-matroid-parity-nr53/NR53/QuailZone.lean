import NR53.RecoveryRegion

/-! Linear chain for the recursion measure. Its levels encode remaining depth, not a physical table or a time oracle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Finset
variable {m D m' D' n N : ℕ} {s B : ℝ}

def path (i : Fin m) := univ.filter fun j : Fin m => j ≤ i

theorem path_le {i j : Fin m} : path i ⊆ path j ↔ i ≤ j := by
  constructor
  · intro v
    exact (mem_filter.mp (v (show i ∈ path i from by simp [path]))).2
  intro a k h
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans a⟩

theorem path_tree (a : 0 < m) (M : Finset (Fin m)) :
    Cuts path path M := by
  refine ⟨⟨?_,?_,?_⟩,fun _ => Subset.rfl,fun _ _ v => Or.inl v.1⟩
  · intro i j eq
    exact le_antisymm (path_le.mp eq.le) (path_le.mp eq.ge)
  · intro i j _ _ _
    exact (le_total i j).imp path_le.mpr path_le.mpr
  · refine ⟨⟨m-1,by omega⟩,?_⟩
    ext i
    simp only [path,mem_filter,mem_univ,true_and,iff_true,Fin.le_def]
    omega

def pathRows (m : ℕ) (a : 0 < m) := univ.erase (⟨0,a⟩ : Fin m)

theorem path_mass (a : 0 < m) : mass (pathRows m a) = m := by
  unfold mass pathRows
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

/-! With an input row bound and a remaining depth, the common fuel suffices for every actual call. -/
def zone (m D : ℕ) (a : 0 < m) (b : D ≤ m) : Region where
  I := Fin m
  H := Fin m
  M := pathRows m a
  S := path
  Y := path
  x := ⟨D-1,by omega⟩
  cuts := path_tree a _
  small := by rw [Fintype.card_fin,path_mass];omega

theorem zone_size (a : 0 < m) (b : D ≤ m) : (zone m D a b).m = m := path_mass a

theorem zone_inner (a : 0 < m) (b : D ≤ m) (k : n ≤ 8*m) :
    (zone m D a b).mid + 1 + Nat.clog 2 n < (zone m D a b).level :=
  rank (pathRows m a) _ _ (by rwa [path_mass])

theorem zone_down (a : 0 < m) (b : D ≤ m) (c : D' ≤ m) (p : 0 < D') (t : D' < D) :
    (zone m D' a c).level < (zone m D a b).mid := by
  change height (pathRows m a) path ⟨D'-1,_⟩ < gate (pathRows m a) path ⟨D-1,_⟩
  apply sub_rank
  exact ⟨path_le.mpr (by change D'-1 ≤ D-1; omega),fun h => by
    have y := path_le.mp h
    change D-1 ≤ D'-1 at y
    omega⟩

end NR53.Recovery.Upper

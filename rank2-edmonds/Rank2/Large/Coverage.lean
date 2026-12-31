import Rank2.Large.ReadView

/-! The compact panels delivered by a batch are exact images with
certified origins. This also handles the initial level, where the
preceding dual space is zero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Code Run Transfer Scheme

variable {m a b d f l n N : ℕ} {I J K O : Type} [Field K]
  [Fintype O] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {p : Zones (Fin m)} {g : Gauge K} {α : Site m I J} {x : Snapshot α K}
  {B E F : Finset (Line m)} {U : Finset J} {P Z : Matrix (Line m) (Line m) K}
  {G : Finset (Fin m)} {e : Epoch m J K} {L : Matrix O (Line m) K}

def covered (p : Zones (Fin m)) (D : Finset (Fin m)) := coords (p.cover D)

theorem covered_mem (p : Zones (Fin m)) {D : Finset (Fin m)} (i : D) :
    coords (p.group i.val) ⊆ covered p D :=
  coords_le (fun _ h => mem_biUnion.mpr ⟨_,i.2,h⟩)

def Stored (x : Snapshot α K) (B : Finset (Line m)) (Z : Matrix (Line m) (Line m) K) :=
  registry x.C x.L B α.W α.Y (ann Z)

structure Coverage (p : Zones (Fin m)) (x : Snapshot α K)
    (B E : Finset (Line m)) (U : Finset J) (P Z : Matrix (Line m) (Line m) K) : Prop where
  r : Seen U (space x.Rᵀ (B ∪ α.W))
  w : Supported α.W x.S
  n : Chart x.N α.Z (space x.Rᵀ α.W)
  split : Divided p (ann Z)
  pair : ∃ F D M, E = D \ F ∧ Chart P F (ann Z) ∧ Chart M D (Stored x B Z)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem Coverage.chart (h : Coverage p x B E U P Z) : ∃ F, Chart P F (ann Z) := by
  obtain ⟨F,_,_,_,hc,_⟩ := h.pair
  exact ⟨_,hc⟩

theorem Coverage.sources (h : Coverage p x B E U P Z) (hp : p.Valid a)
    (hg : Closed p G) (hs : coords G ⊆ B) (hr : e.rhs = x.right)
    (hprior : Prior p x.center e.rhs Z) :
    Sourced p G x.center e.rhs Z (localTask x G E U P) (Large.sources U E) := by
  obtain ⟨F,D,M,rfl,hc,hm⟩ := h.pair
  exact Sourced.join hc h.split hp hg rfl hprior hm le_sup_left
    (registry_exterior h.w hs _ _ _ _ _ _ _) (by rw [hr]; exact right_sources h.n h.r hs)

theorem zero_chart (K : Type) [Field K] (m : ℕ) :
    Large.Chart (0 : Matrix (Line m) (Line m) K) univ
      (ann (0 : Matrix (Line m) (Line m) K)) := by
  rw [ann,Matrix.transpose_zero,mulVecLin_zero,LinearMap.ker_zero]
  constructor
  · simp
  · simp
  · simp
  · intro x hx
    rw [Matrix.zero_mulVec]
    exact funext fun i => (hx _ (mem_univ _)).symm

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem Coverage.initial (p : Zones (Fin m)) (h : x.Ready g b n)
    (hr : Seen U (space x.Rᵀ (B ∪ α.W))) : Coverage p x B ∅ U 0 0 := by
  have hz : ann (0 : Matrix (Line m) (Line m) K) = ⊤ := by
    rw [ann,Matrix.transpose_zero,mulVecLin_zero,LinearMap.ker_zero]
  refine ⟨hr,h.support,h.quotient,?_,univ,univ,0,by simp,zero_chart _ _,?_⟩
  · rw [hz]; exact fun _ _ _ _ => Submodule.mem_top
  · simpa only [Stored,registry,hz,top_sup_eq] using zero_chart K m

end Rank2.Large.Site

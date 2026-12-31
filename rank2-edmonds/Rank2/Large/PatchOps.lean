import Rank2.Large.CoordPanel
import Rank2.Large.SparseDeck

/-! Implementation of patching, and the two sparse views used for
the local constraint dictionary and its compressed dual generators. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Code Run Finset
variable {m a b : ℕ} {K I : Type} [Field K] {p : Zones (Fin m)}
  {G : Finset (Fin m)} {V : Submodule K (Line m → K)}
  {P : Matrix (Line m) (Line m) K} {J : Finset (Line m)}
  {Q : Matrix (Line G.card) (Line G.card) K}

theorem Chart.outside (hp : Chart P J V) (hv : Divided p V) (hg : Closed p G)
    {i j : Line m} (hi : i.1 ∈ G) (hj : j.1 ∉ G) : P i j = 0 := by
  have hh : P * proj K G = proj K G * P := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hp.commutes hv hg]
  have he := congrFun (congrFun hh i) j
  rwa [proj_mul,mul_proj,ite_eq_left hi,ite_eq_right hj,eq_comm] at he

theorem patched (P : Matrix (Line m) (Line m) K)
    (Q : Matrix (Line G.card) (Line G.card) K)
    (i j : Line G.card) : Large.patch G P Q (label G i) (label G j) = Q i j := by
  have he := retract G Q
  rw [localM_eq] at he
  rw [Large.patch,Matrix.add_apply,Matrix.sub_apply,mul_proj,ite_eq_left (label_mem G _),
    sub_self,zero_add]
  exact congrFun (congrFun he i) j

theorem Chart.intact (hp : Chart P J V) (hv : Divided p V) (hg : Closed p G)
    (Q : Matrix (Line G.card) (Line G.card) K) (i j : Line m)
    (h : ∀ t u, ¬(label G t = i ∧ label G u = j)) :
    Large.patch G P Q i j = P i j := by
  rw [Large.patch,Matrix.add_apply,Matrix.sub_apply,mul_proj]
  by_cases hj : j.1 ∈ G
  · have hi : i.1 ∉ G := by
      intro hi
      obtain ⟨t,ht⟩ := label_onto hi
      obtain ⟨u,hu⟩ := label_onto hj
      exact h t u ⟨ht,hu⟩
    have hp0 : P i j = 0 := by
      have hh : P * proj K G = proj K G * P := by
        apply Matrix.ext_of_mulVec_single
        intro i
        rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hp.commutes hv hg]
      have he := congrFun (congrFun hh i) j
      rwa [proj_mul,mul_proj,ite_eq_left hj,ite_eq_right hi] at he
    have he : proj K G * extendM G Q = extendM G Q := by
      rw [extendM,← axis_long]
      simp only [Matrix.mul_assoc,Matrix.mul_assoc (axis K G) _ _ |>.symm,axis_short,
        Matrix.one_mul]
    rw [ite_eq_left hj,hp0,sub_self,zero_add,← he,proj_mul,ite_eq_right hi]
  · have he : extendM G Q * proj K G = extendM G Q := by
      rw [extendM,Matrix.mul_assoc,axis_proj]
    rw [ite_eq_right hj,sub_zero,← he,mul_proj,ite_eq_right hj,add_zero]

variable [DecidableEq K] {g : Gauge K} [Fintype I]

omit [Fintype I] in
theorem Chart.patch_ok (hp : Chart P J V) (hv : Divided p V) (hg : Closed p G)
    (g : Gauge K) (Q : Matrix (Line G.card) (Line G.card) K) :
    Meets ((Rewrite.panel (label G)).run (height g) (P,Q)) (Large.patch G P Q)
      (Rewrite.cost (Fintype.card (Line G.card))) 0 :=
  Rewrite.panel_ok g _ (label_inj G) P Q (patched P Q) (hp.intact hv hg Q)

def columnView (p : Zones (Fin m)) (f : I → Line m) : Deck (Mat (Line m) (Line m)) (Line m) I :=
  ⟨fun u => coords (p.group (f u).1),fun i u => get .arg (f u) i⟩

omit [Fintype I] in
theorem Chart.view (hp : Chart P J V) (hv : Divided p V) (h : p.Valid a) (hs : Small g b P)
    (f : I → Line m) :
    (columnView p f).Good g b (a*2) 4 P ((Pᵀ).submatrix id f) := by
  constructor
  · intro j
    exact (coords_size _).le.trans (Nat.mul_le_mul_right _ (h.size _))
  · intro i j hi
    exact hp.outside hv (h.closed _) (h.self _) (mt (in_coords ..).mpr hi)
  · exact fun _ _ _ => ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hs _ _⟩

def liftedView (t : CompactIndex.Book G) (I : Type) [Fintype I] :
    Deck (Mat (Line G.card) I) (Line m) I :=
  ⟨fun _ => coords G,fun i u => if h : i.1 ∈ G then get .arg (t.inner i h) u else .lit false⟩

theorem liftedView_ok {X : Matrix (Line G.card) I K}
    (hs : Small g b X) (ha : G.card ≤ a) :
    (liftedView (CompactIndex.canonical G) I).Good g b (a*2) 4 X ((axis K G)ᵀ * X) := by
  constructor
  · exact fun _ => (coords_size _).le.trans (Nat.mul_le_mul_right _ ha)
  · intro i j hi
    change (((axis K G)ᵀ * X).col j) i = _
    rw [Matrix.col_mul_eq_mulVec_col]
    exact lifted_off _ _ (mt (in_coords ..).mpr hi)
  · intro j i hi
    have h : i.1 ∈ G := (in_coords ..).mp hi
    have he : ((axis K G)ᵀ * X) i j = X ((CompactIndex.canonical G).inner i h) j := by
      let k := (CompactIndex.canonical G).inner i h
      change (((axis K G)ᵀ * X).col j) i = (X.col j) k
      have hh : label G k = i := CompactIndex.inner_eq G i h
      rw [Matrix.col_mul_eq_mulVec_col,← lifted_at G (X.col j) k,hh]
    rw [he]
    simp only [liftedView,h,↓reduceDIte]
    exact ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hs _ _⟩

end Rank2.Large

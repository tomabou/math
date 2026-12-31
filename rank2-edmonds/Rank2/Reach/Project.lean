import Rank2.Reach.Induct

/-! Specializations of the two-point identity. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal

variable {P : Plan m} {l : Fin m}

theorem origin_regular (B : Matrix T T K) : regular B (scales 0) := by
  simp [regular,scal_zero]

theorem mask_map (s : Support m) (f : K →+* F) : (mask s K).map f = mask s F :=
  proj_map _ _

theorem mask_commute (s : Support m) (x : Fin m → K) :
    mask s K * scales x = scales x * mask s K := by
  simp only [mask,scales,Matrix.diagonal_mul_diagonal,mul_comm]

theorem mask_kills (h : ∀ i, s i = true → x i = 0) : mask s K * scales x = 0 := by
  rw [mask,scales,Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_zero (n:=T) (α:=K) using 2
  funext r
  cases e : s r.1
  · simp
  · simp [h _ e]

theorem Two.left (h : Two A B D s) : Silent (A * mask s K) B D := by
  have hh := h _ (liftHom m K) 0 (vars m K) (origin_regular _) (good B)
  rw [mixed,outL_origin,scal_zero,sub_zero,Matrix.mul_assoc _ (scales _),
    to_inR (good B),← Matrix.mul_assoc,← mask_map s (liftHom m K),← Matrix.map_mul] at hh
  exact hh

theorem Two.moving (h : Two A B D s) (hx : ∀ i, s i = true → x i = 0)
    (hr : regular B (scales x)) : Silent A B (mask s K * inR B D x) := by
  let f := liftHom m K
  have he := resolves_map (of_regular hr) f
  rw [scales_map] at he
  have hc : (inR B D x).map f = inR (B.map f) (D.map f) (f ∘ x) := by
    simp only [inR,moveR,Matrix.map_add f (map_add f),Matrix.map_mul,he.res_eq]
  have hu := h _ f (vars m K) (f ∘ x) (good B) he.regular
  have hz : mask s _ * scales (f ∘ x) = 0 := by
    apply mask_kills
    intro i hi
    rw [Function.comp_apply,hx i hi,map_zero]
  rw [mixed,Matrix.mul_assoc _ (mask s (FunctionField m K)),Matrix.mul_sub,hz,zero_sub,mask_commute,
    Matrix.mul_neg,Matrix.neg_mul,neg_eq_zero,← Matrix.mul_assoc,from_outL (good B),
    Matrix.mul_assoc,← hc,← mask_map s (liftHom m K),← Matrix.map_mul] at hu
  exact hu

theorem Two.right (h : Two A B D s) : Silent A B (mask s K * D) := by
  have hh := h.moving (x:=0) (by simp) (origin_regular _)
  rw [inR_origin] at hh
  exact hh

theorem Two.cross (h : Two A B D s) (hx : ∀ i, s i = true → x i = 0)
    (hr : regular B (scales x)) : Silent A B (mask s K * B * res B (scales x) * D) := by
  have hh := h.moving hx hr
  have ht : mask s K * inR B D x = mask s K * D + mask s K * B * res B (scales x) * D := by
    rw [inR,moveR,Matrix.mul_add]; simp only [Matrix.mul_assoc]
  rw [ht] at hh
  have hu := h.right
  unfold Silent at *
  simpa only [Matrix.map_add _ (map_add _),Matrix.mul_add,hu,zero_add] using hh

def Narrow (A : Matrix I T K) (s : Support m) :=
  ∀ i j, s i = true → s j = true → ∀ u v, Parallel (A.col (i,u)) (A.col (j,v))

theorem narrow (hp : Pattern P (genL A B) (genR B D)) (l : Fin m) :
    Narrow A (P.slice l) := by
  intro i j hi hj u v
  obtain ⟨ha,he⟩ := Plan.mem.mp hi
  obtain ⟨hb,hf⟩ := Plan.mem.mp hj
  apply sp_parallel (B:=B)
  exact (hp.same i i ha ha rfl u).symm.trans
    (hp.same i j ha hb (he.trans hf.symm) v) (hp.alive i ha)

theorem no_crossing [Fintype I] (h : Live A) (ha : Apart A s) {q : Support m}
    (hq : Narrow A q) (hi : q i = true) (hj : q j = true) (hs : s i = true) :
    s j = true := by
  by_contra! hh
  have hj' : s j = false := by simpa using hh
  have hr := ha i j hs hj'
  obtain ⟨u,hu⟩ := live_witness h i
  have he : (fromCols (A.submatrix id (Prod.mk i)) (A.submatrix id (Prod.mk j))).rank ≤ 1 := by
    apply Parallel.rank_le _ hu
    rintro (v|v)
    · exact hq i i hi hi u v
    · exact hq i j hi hj u v
  omega

theorem separate [Fintype I] (h : Live A) (ha : Apart A s) (hs : Silent A B D) :
    Two A B D s := by
  classical
  obtain ⟨P,hp⟩ := hs.pattern
  let f (l : Fin m) := decide (∃ i, P.slice l i = true ∧ s i = true)
  apply unions hs hp f
  intro i hi
  have e : P.slice (P.label i) i = true := Plan.mem.mpr ⟨hi,rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [show f (P.label i) = _ from rfl,decide_eq_true_eq]
  exact ⟨fun ht => ⟨i,e,ht⟩, by
    rintro ⟨j,hj,ht⟩
    exact no_crossing h ha (narrow hp _) hj e ht⟩

end Rank2.Reach

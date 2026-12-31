import Rank2.Internal.Radial

/-! Two scalar labels and an adjoint pair. The two orders are read
directly from the four labels. The projectors need no normalization
and no eigenvector calculations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut Transfer Pencil

variable {m : ℕ} {K L : Type} [Field K] [Field L] {i j k : Fin m} {W : Cells m K}
    {D : Frames m K} {h x y : Fin m → K} {z : Col K} {a b c d t : K} {A S : Mid m K}
    {u v : State m K} {M N : Mat2 K} {R : Fin m → Fin m → Prop}

structure Spectrum (M : Mat2 K) (a b : K) : Prop where
  trace : M.trace = a+b
  det : M.det = a*b

def projects (M : Mat2 K) (b : K) := M - b • 1

def Bright (M : Mat2 K) (a : K) (N : Mat2 K) := N = M ∨ N = a • 1
def InPalette (M : Mat2 K) (a b : K) (N : Mat2 K) :=
  Bright M a N ∨ Bright M.adjugate b N

def route (A : Mid m K) (M : Mat2 K) (a : K) (i j : Fin m) :=
  i ≠ j ∧ Bright M a (block A i j)

structure Ordered (A : Mid m K) (k : Fin m) (M : Mat2 K) (a b : K) : Prop where
  distinct : a ≠ b
  values : Spectrum M a b
  labels : ∀ i j, i ≠ k → j ≠ k → i ≠ j → InPalette M a b (block A i j)
  first : Chain (leaves k) (route A M a)
  second : Chain (leaves k) (route A M.adjugate a)

theorem Spectrum.adj (h : Spectrum M a b) : Spectrum M.adjugate a b := by
  constructor
  · rw [← h.trace]; simp [Matrix.adjugate_fin_two,Matrix.trace_fin_two,add_comm]
  · rw [← h.det]; simp [Matrix.adjugate_fin_two,Matrix.det_fin_two,mul_comm]

theorem Spectrum.sum (h : Spectrum M a b) :
    projects M b + projects M.adjugate b = (a-b) • 1 := by
  rw [projects,projects,sub_add_sub_comm,total_adj,h.trace]; module

theorem Spectrum.low (h : Spectrum M a b) :
    projects M b * M.adjugate = b • projects M b := by
  rw [projects,Matrix.sub_mul,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,h.det,
    adj_eq,h.trace]
  module

theorem Spectrum.high (h : Spectrum M a b) :
    projects M b * M = a • projects M b := by
  have he := h.low
  rw [adj_eq,h.trace,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one] at he
  apply neg_injective
  rw [← sub_eq_zero,show -(projects M b * M) - -(a • projects M b) =
    ((a+b) • projects M b - projects M b * M) - b • projects M b by module,he,sub_self]

theorem Bright.high (h : Bright M a N) (hs : Spectrum M a b) :
    projects M b * N = a • projects M b := by
  rcases h with rfl|rfl
  · exact hs.high
  · rw [Matrix.mul_smul,Matrix.mul_one]

theorem Bright.low (h : Bright M.adjugate b N) (hs : Spectrum M a b) :
    projects M b * N = b • projects M b := by
  rcases h with rfl|rfl
  · exact hs.low
  · rw [Matrix.mul_smul,Matrix.mul_one]

theorem InPalette.flip (h : InPalette M a b N) : InPalette M.adjugate a b N := by
  unfold InPalette Bright at *
  rw [adj_adj]; tauto

theorem from_chain (hs : Spectrum M a b) (hr : Chain (leaves k) (route A M a))
    (hv : ∀ i j, i ≠ k → j ≠ k → i ≠ j → InPalette M a b (block A i j)) :
    Radial A k (projects M b) a b (route A M a) := by
  refine ⟨hr,fun _ _ _ _ _ he => he.2.high hs,?_⟩
  intro i j hi hj hij he
  have hn : ¬Bright M a (block A i j) :=
    fun hb => (hr.total _ hi _ hj hij).mp ⟨hij,hb⟩ he
  exact ((hv _ _ hi hj hij).resolve_left hn).low hs

theorem Ordered.map (h : Ordered A k M a b) (e : K →+* L) :
    Ordered (A.map e) k (M.map e) (e a) (e b) := by
  have hm (N : Mat2 K) (c : K) (i j : Fin m) :
      Bright (N.map e) (e c) (block (A.map e) i j) ↔ Bright N c (block A i j) := by
    have hi : Function.Injective (fun T : Mat2 K => T.map e) := by
      intro V B hh
      ext p q; exact e.injective (congrFun (congrFun hh p) q)
    have he : (c • (1 : Mat2 K)).map e = e c • 1 := by
      ext p q; by_cases h : p = q <;> simp [h]
    rw [Bright,block_map,← he,Bright,hi.eq_iff,hi.eq_iff]
  have hv (N : Mat2 K) : route (A.map e) (N.map e) (e a) = route A N a := by
    ext; simp [route,hm]
  refine ⟨fun ha => h.distinct (e.injective ha),⟨?_,?_⟩,?_,?_,?_⟩
  · simpa only [Matrix.trace_fin_two,map_add,Matrix.map_apply] using congrArg e h.values.trace
  · simpa only [Matrix.det_fin_two,map_mul,map_sub,Matrix.map_apply] using congrArg e h.values.det
  · intro i j hi hj hij
    rw [InPalette,← adj_map,hm,hm]; exact h.labels i j hi hj hij
  · rw [hv]; exact h.first
  · rw [← adj_map,hv]; exact h.second

theorem Ordered.eq (h : Ordered A k M a b) (hv : Responds A v y z)
    (hd : ∀ i, i ≠ k → Pure (block A i i)) (hy : y k = 0) :
    accum A y a k • (z + b • (∑ j, v j)) =
      accum A y b k • (z + a • (∑ j, v j)) := by
  have h₁ := (from_chain h.values h.first h.labels).equal hv hd hy
  have h₂ := (from_chain h.values.adj h.second
    (fun i j hi hj hij => (h.labels i j hi hj hij).flip)).equal hv hd hy
  have he := congrArg₂ (· + ·) h₁ h₂
  simp only [← smul_add,add_add_add_comm (_*z) (_ • _),
    ← Matrix.add_mul,h.values.sum,Matrix.smul_mul,Matrix.one_mul] at he
  apply smul_right_injective (Col K) (sub_ne_zero.mpr h.distinct)
  rw [smul_comm a (a-b),smul_comm b (a-b),← smul_add,← smul_add,
    smul_comm (accum A y a k) (a-b),smul_comm (accum A y b k) (a-b)] at he
  exact he

end Rank2.Internal.Star

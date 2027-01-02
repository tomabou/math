import NR53.Retract
import NR53.JoinLocal

/-! The reachable subspace is given in dual form, using only
nonvanishing of tests on actual subsets over the original field. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
section
open Matrix Finset

section
variable {F I U H K : Type} [Field F] [Field K] [Algebra F K]
  [Fintype I] [DecidableEq I] {D : Family F I U}

def Family.inputRow (D : Family F I U) (c : I → F) : Family F I U :=
  { D with c := c }

namespace Hubs
variable (R : Hubs D H) (S : Finset U) (c z x : I → F)

def inputRow (c : I → F) : Hubs (D.inputRow c) H :=
  ⟨R.ofAxis,R.hub,R.tip,R.own,R.diff,R.cover,R.exists_tip,R.direction⟩

def Blocks := ∀ T ⊆ S, ¬(R.inputRow c).success z T
def W : Submodule F (I → F) where
  carrier := {x | ∀ z, R.Blocks S c z → z ⬝ᵥ x = 0}
  zero_mem' _ _ := dotProduct_zero _
  add_mem' a b z p := by rw [dotProduct_add,a z p,b z p,zero_add]
  smul_mem' r _ a z p := by rw [dotProduct_smul,a z p,smul_zero]

theorem blocks_iff : R.Blocks S c z ↔ ∀ x ∈ R.W S c, z ⬝ᵥ x = 0 := by
  refine ⟨fun h _ a => a _ h,fun h T q a => ?_⟩
  let f := R.port T
  have e := D.form.pull f
  obtain ⟨b,v,l,m⟩ := (test_iff e).mp a
  let y := ∑ i, v i • axis F (f i)
  have u (r) : r ⬝ᵥ y = (r ∘ f) ⬝ᵥ v := by
    unfold y
    rw [dotProduct_sum]
    simp only [dotProduct_smul,dot_axis,smul_eq_mul]
    rw [dotProduct_comm (r ∘ f)]; rfl
  apply m
  rw [zero_mul,zero_add]
  change (z ∘ f) ⬝ᵥ v = 0
  rw [← u]
  apply h
  intro r p
  rw [u]
  by_contra d
  exact p _ q ((test_iff e).mpr ⟨b,v,l,by rwa [zero_mul,zero_add]⟩)

variable (K) in
theorem blocks_over :
    (R.over K).Blocks S (algebraMap F K ∘ c) (algebraMap F K ∘ z) ↔ R.Blocks S c z := by
  have h (T) : ((R.over K).inputRow (algebraMap F K ∘ c)).success (algebraMap F K ∘ z) T ↔
      (R.inputRow c).success z T := by
    have e := test_map (algebraMap F K) (A := D.B.submatrix (R.port T) (R.port T))
      (c := c ∘ R.port T) (z := z ∘ R.port T) (a := 0)
    rw [map_zero] at e
    exact e
  simp only [Blocks,h]

theorem retract {z : I → K} (p : K →ₗ[F] F)
    (h : (R.over K).Blocks S (algebraMap F K ∘ c) z) :
    R.Blocks S c (p ∘ z) :=
  fun T q e => h T q (lift_test (D.form.pull (R.port T)) (z := z ∘ R.port T) p e)

variable (K) in
theorem W_over :
    algebraMap F K ∘ x ∈ (R.over K).W S (algebraMap F K ∘ c) ↔ x ∈ R.W S c := by
  constructor
  · intro h z b
    have e := h _ ((R.blocks_over K S c z).mpr b)
    exact (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp
      (by rwa [RingHom.map_dotProduct])
  · intro h z b
    apply dual_separates (F := F)
    intro p
    rw [project_dot]
    exact h _ (R.retract S c p b)

variable [Fintype U] [Infinite F]

theorem blocks_out :
    R.Blocks S c z ↔ ∀ t, (∀ i, i ∉ S → t i = 0) → D.Firm t →
      z ⬝ᵥ w D.B (D.L t) c = 0 := by
  have h := not_congr ((R.inputRow c).observes z S)
  simp only [not_exists,not_and,not_not] at h
  exact h.symm

theorem all_blocks : R.Blocks univ D.c z ↔ D.Annihilates z := by
  simpa [Blocks,inputRow,Family.inputRow] using (R.annihilator z).symm

variable {x} {t : U → F}
theorem exact_space (g : D.Generic t) :
    x ∈ R.W univ D.c ↔ R.Target t x := by
  constructor
  · intro h
    apply submodule_test (W := R.predicted t)
    intro z u
    exact h z ((R.all_blocks z).mpr (fun _ b => u _ (any_out b g R)))
  · intro h z q
    exact h.test g ((R.all_blocks z).mp q)

end Hubs

end

/-! Local feedback with the other parameters set to zero
describes precisely the span for the restricted edge set. -/
section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {t s : U → F}

namespace Family
open Classical

def keep (s : U → F) (S : Finset U) (i : U) := if i ∈ S then s i else 0

omit [DecidableEq I] [Fintype U] in
theorem keep_part (D : Family F I U) (s) (S T : Finset U) :
    D.part (keep s S) T = D.part s (T ∩ S) := by
  unfold part
  rw [← filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro i _
  simp [keep,ite_smul]

omit [Fintype U] in
theorem Firm.keep (h : D.Firm s) (S : Finset U) : D.Firm (Family.keep s S) := by
  intro T
  rw [keep_part]
  exact h _

omit [DecidableEq I] in
theorem part_all (D : Family F I U) {S : Finset U}
    (p : ∀ i, i ∉ S → s i = 0) : D.part s S = D.L s := by
  apply sum_subset (subset_univ S)
  intro i _ h
  rw [p _ h,zero_smul]

end Family
namespace Hubs
variable {R : Hubs D H} {k : H} {c z x : I → F} [Infinite F]

theorem blocks_local :
    R.Blocks (R.group t k) c z ↔ ∀ s, D.Firm s → z ⬝ᵥ R.localOut t s k c = 0 := by
  classical
  rw [blocks_out]
  constructor
  · intro h s a
    have e := h (Family.keep s (R.group t k)) (fun i b => ite_eq_right b) (a.keep (R.group t k))
    rw [Family.L,Family.keep_part,univ_inter] at e
    exact e
  · intro h s p a
    have e := h s a
    rwa [localOut,restrict,D.part_all p] at e

theorem local_space (h : x ∈ R.W (R.group t k) c) :
    R.Here t k x ∧ x ⬝ᵥ c = 0 := by
  constructor
  · intro i u
    rw [← axis_dot x i]
    apply h
    rw [blocks_local]
    intro s a
    rw [axis_dot,local_action _ _ _ _ a]
    exact R.restrict_here _ _ _ _ i u
  · rw [dotProduct_comm]
    exact h _ (blocks_local.mpr (fun _ a => (a _).orthogonal _))

theorem local_generate (g : D.Generic t) (b : R.Full t k)
    (u : R.Here t k x) (h : x ⬝ᵥ R.normal t k = 0) :
    x ∈ R.W (R.group t k) (R.normal t k) := by
  intro z q
  rw [blocks_local] at q
  rw [← u.eq,← cut_dot]
  apply (full_member g b u h).test g
  intro s a
  have r := any_out a g R
  obtain ⟨d,e⟩ := local_ratio (b.normal_ne g) (v := D.c+R.feed t (D.out s) k)
    (fun y l m => by
      rw [dotProduct_add,(initial_ok g R k).1 b _ l m,feed,(external_ok g r k).1 b _ l m,add_zero])
  rw [cut_dot,R.local_equation a t k,R.local_match _ _ _ _ (d • R.normal t k)
    (by rw [cut_smul,e]),local_smul,dotProduct_smul,q s a,smul_zero]

theorem W_scale {S : Finset U} {c' : I → F} {a : F} (ne : a ≠ 0)
    (p : R.cut t k c' = a • R.cut t k c) (e : S = R.group t k) :
    R.W S c' = R.W S c := by
  subst S
  have v (z) : R.Blocks (R.group t k) c' z ↔ R.Blocks (R.group t k) c z := by
    rw [blocks_local,blocks_local]
    apply forall_congr'
    intro s
    rw [R.local_match t s k c' (a • c) (by rw [cut_smul,p]),
       local_smul,dotProduct_smul,smul_eq_mul,mul_eq_zero,or_iff_right ne]
  ext x
  change (∀ z, R.Blocks _ c' z → _) ↔ ∀ z, R.Blocks _ c z → _
  simp only [v]

end Hubs

end

end

/-! Descend any nonzero equation of a full component. The choice of
functional depends only on the equation, hence agrees on the whole
component. No evaluation at a base-field parameter is needed. -/
section
open Matrix Finset Classical
variable {F K I U H : Type} [Field F] [Field K] [Algebra F K] [Fintype I]
  [DecidableEq I] [Fintype U] {D : Family F I U}

omit [Fintype I] [DecidableEq I] [Algebra F K] in
theorem select_dual [Module F K] (v : I → K) :
    ∃ p : K →ₗ[F] F, v ≠ 0 → p ∘ v ≠ 0 := by
  by_cases e : v = 0
  · exact ⟨0,fun h => False.elim (h e)⟩
  obtain ⟨i,h⟩ := dot_separates e
  by_contra! q
  exact h (dual_separates (F := F) (fun p => congrFun (q p |>.2) i))

def baseRow (F : Type) [Field F] [Module F K] (v : I → K) :=
  (select_dual (F := F) v).choose ∘ v

namespace Hubs
variable (R : Hubs D H) (t : U → K) (k : H)

def outer (R : Hubs D H) (t : U → F) (k : H) := R.cut t k (R.normal t k)

def lineRow : I → F := baseRow F ((R.over K).outer t k)

variable {R t k} {l : H} (g : (D.over K).Generic t)

theorem outer_eq {s : U → F} (h : R.Linked s k l) :
    R.outer s k = R.outer s l := by
  have e : R.group s k = R.group s l := by
    ext i
    simp only [group,mem_filter]
    exact and_congr_right fun _ => ⟨fun a => h.symm.trans a,fun a => h.trans a⟩
  rw [outer,outer,h.cut,normal,normal,outside,outside,e]

theorem line_eq (h : (R.over K).Linked t k l) : R.lineRow t k = R.lineRow t l := by
  rw [lineRow,lineRow,outer_eq h]

theorem line_here (R : Hubs D H) (t : U → K) (k : H) :
    (R.over K).Here t k (algebraMap F K ∘ R.lineRow t k) := by
  intro i h
  simp [lineRow,baseRow,outer,cut,h]

include g
theorem line_ne (h : (R.over K).Full t k) : R.lineRow t k ≠ 0 :=
  (select_dual _).choose_spec (h.normal_ne g)

variable [Infinite K]

theorem line_blocks (R : Hubs D H) (k : H) (h : (R.over K).Full t k) :
    R.Blocks univ D.c (R.lineRow t k) := by
  apply R.retract univ D.c
    ((select_dual (F := F) ((R.over K).outer t k)).choose)
  apply ((R.over K).all_blocks _).mpr
  intro s a
  rw [outer,cut_dot,dotProduct_comm]
  exact (any_out a g _).1 k h

theorem line_factor (h : (R.over K).Full t k) :
    ∃ b : K, b ≠ 0 ∧ algebraMap F K ∘ R.lineRow t k = b • (R.over K).outer t k := by
  let Q := R.over K
  have e := (R.blocks_over K univ D.c (R.lineRow t k)).mpr (line_blocks g R k h)
  have u := (Q.all_blocks _).mp e
  obtain ⟨b,m⟩ := local_ratio (h.normal_ne g) (v := algebraMap F K ∘ R.lineRow t k)
    (fun x a p => (dotProduct_comm _ _).trans ((full_member g h a p).test g u))
  rw [(line_here R t k).eq] at m
  refine ⟨b,?_,m⟩
  intro p
  rw [p,zero_smul] at m
  apply line_ne g h
  ext i
  exact (map_eq_zero_iff _ (algebraMap F K).injective).mp (congrFun m i)

theorem line_test_iff (h : (R.over K).Full t k) (x : I → F) :
    R.lineRow t k ⬝ᵥ x = 0 ↔
      (R.over K).cut t k (algebraMap F K ∘ x) ⬝ᵥ (R.over K).normal t k = 0 := by
  obtain ⟨b,u,v⟩ := line_factor g h
  rw [← map_eq_zero_iff _ (algebraMap F K).injective,RingHom.map_dotProduct,
    v,smul_dotProduct,smul_eq_mul,mul_eq_zero,or_iff_right u,outer,cut_dot,dotProduct_comm]

end Hubs

end

end NR53.Skew

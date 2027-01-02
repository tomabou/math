import NR53.SpinIdentify
import NR53.SpinPrice
import NR53.SpinShear
import NR53.OpenProof
import NR53.TightUnique

/-! Finite-dimensional spaces of bounded price, used only to transport identities through an inverse. They are never built by the solver. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}

theorem generated (A : Finset I) :
    ∃ S : Finset D, ∀ x : D, push (project A) x ∈ Submodule.span F (S : Set D) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨{1},fun x => ?_⟩
    rw [expand_empty,Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | @insert i A e ih =>
    obtain ⟨S,h⟩ := ih
    let T := S ∪ S.image (basisElt F i * ·)
    let G := Submodule.span F (T : Set D)
    have sub : Submodule.span F (S : Set D) ≤ G :=
      Submodule.span_mono (fun _ g => mem_union_left _ g)
    refine ⟨T,fun x => ?_⟩
    rw [step e]
    apply G.add_mem (sub (h x))
    have m := h (cut (coord F i) x)
    generalize push (project A) (cut (coord F i) x) = z at m ⊢
    induction m using Submodule.span_induction with
    | mem v r =>
      exact Submodule.subset_span (mem_union_right _ (mem_image_of_mem _ r))
    | zero => rw [mul_zero]; exact G.zero_mem
    | add v w _ _ a b => rw [mul_add]; exact G.add_mem a b
    | smul t v _ h => rw [mul_smul_comm]; exact G.smul_mem _ h

theorem finite [Fintype I] : FiniteDimensional F D := by
  obtain ⟨S,h⟩ := generated (F:=F) (univ : Finset I)
  exact ⟨S,eq_top_iff.mpr (fun x _ => by simpa only [expand_univ] using h x)⟩

def limit (F : Type) [Field F] (p s : I → ℤ) (w b : ℤ) : Submodule F (Ext F (I → F)) where
  carrier := {x | ∃ y, Exposure p s w b x y}
  zero_mem' := ⟨_,.zero⟩
  add_mem' := by rintro _ _ ⟨_,a⟩ ⟨_,h⟩; exact ⟨_,a.add h⟩
  smul_mem' := by rintro t _ ⟨_,h⟩; exact ⟨_,h.scale t⟩

theorem Filters.reverse [Fintype I] (g : Filters B p s p s) : Filters B.symm p s p s := by
  let : FiniteDimensional F D := finite
  intro w b x y h
  let H := limit F p s w b
  have r : ∀ z ∈ H, B.toLinearMap z ∈ H := by
    rintro z ⟨u,c⟩
    exact g c
  let L : H →ₗ[F] H := B.toLinearMap.restrict r
  have a : Function.Injective L := by
    intro z k e
    exact Subtype.ext (B.injective (congrArg Subtype.val e))
  obtain ⟨z,m⟩ := LinearMap.injective_iff_surjective.mp a ⟨x,y,h⟩
  have e : B z = x := congrArg Subtype.val m
  rw [← e,B.symm_apply_apply]
  exact z.property

/-! When the pivot is shortened or extended, the unused part of the pivot column respects the new prices in both directions. -/
section
variable {q t u d : I → ℤ} {X Y : List I}

section
variable [Fintype I] {M L : (I → F) ≃ₗ[F] (I → F)}
variable {a k : I} {v : I → F} {l : ℤ}

section

theorem total_stretch (p : I → ℤ) (a : I) (l : ℤ) :
    ∑ i, stretch p a l i = (∑ i, p i) - Fintype.card I*l + 2*l := by
  have e := stretch_weight p a l (nodup_toList univ)
  rw [weight,weight,← List.sum_toFinset _ (nodup_toList _),
    ← List.sum_toFinset _ (nodup_toList _),toList_toFinset,length_toList] at e
  simpa using e

theorem total_twist (p : I → ℤ) (e : X.Nodup) :
    ∑ i, twist X p i = (∑ i, p i) - 2*weight p X := by
  have r (i : I) : twist X p i = p i - 2*(if i ∈ X.toFinset then p i else 0) := by
    by_cases w : i ∈ X <;> simp [twist,w]
    ring
  simp_rw [r]
  rw [sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,List.sum_toFinset _ e]
  rfl

namespace PivotAt
variable (r : PivotAt M p s q t a k l)

theorem before : Flag r.tail p s q t := by
  intro i j h
  rw [r.tail_coeff] at h
  by_cases b : M (axis F i) j = 0
  · rw [b,zero_sub,neg_ne_zero] at h
    obtain ⟨c,z⟩ := r.allowed.coeff _ (left_ne_zero_of_mul h)
    obtain ⟨e,u⟩ := r.flag a _ (right_ne_zero_of_mul h)
    exact ⟨e.trans c,u.trans z⟩
  exact r.flag _ _ b

theorem cutoff {i : I} (u : i ≠ a) (h : r.tail (axis F i) k ≠ 0) :
    2*l ≤ p i - p a := by
  by_contra! e
  have b := (r.before _ _ h).1
  rw [← r.price] at b
  rw [r.tail_coeff,offset,rho,ite_eq_left ⟨by omega,e⟩,show axis F i a = 0 by
    simp [axis,Ne.symm u],sub_zero,div_mul_cancel₀ _ r.coeff,sub_self] at h
  exact h rfl

theorem after : Flag r.tail (stretch p a l) s (stretch q k l) t := by
  intro i j h
  obtain ⟨e,w⟩ := r.before i j h
  have := r.pos
  refine ⟨?_,w⟩
  rw [stretch,stretch]
  by_cases z : k = j
  · subst j
    by_cases m : a = i
    · simp [m,e]
    · have d := r.cutoff (Ne.symm m) h
      have := r.price
      simp [m]; omega
  · rw [ite_eq_right z]
    split <;> omega

end PivotAt

end

/-! Linear maps on equality parts. Exact expressions are propagated through compositions and through inverses. -/
section
variable {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}

def Law (B : Op) (T : D →ₗ[F] D) (p s q t : I → ℤ) :=
  ∀ ⦃w b : ℤ⦄ ⦃x y : D⦄, Exposure p s w b x y → Exposure q t w b (B x) (T y)

omit [Fintype I] in
theorem Law.filters (r : Law B T p s q t) : Filters B p s q t :=
  fun {_ _ _ _} e => ⟨_,r e⟩

omit [Fintype I] in
theorem Law.chain (r : Law B T p s q t) (m : Law E U q t u d) :
    Law (B.trans E) (U.comp T) p s u d :=
  fun {_ _ _ _} e => m (r e)

theorem Law.back (r : Law B T p s q t) (m : Filters B.symm q t p s)
    (e : Exposure q t w b x y) :
    ∃ z, Exposure p s w b (B.symm x) z ∧ T z = y := by
  obtain ⟨z,g⟩ := m e
  have a := r g
  rw [B.apply_symm_apply] at a
  exact ⟨z,g,identical a e⟩

def level (M : (I → F) ≃ₗ[F] (I → F)) (p q : I → ℤ) : V →ₗ[F] V :=
  Matrix.toLin' (Matrix.of fun j i => if q j = p i then M (axis F i) j else 0)

theorem level_apply (i j : I) :
    level M p q (axis F i) j = if q j = p i then M (axis F i) j else 0 := by
  rw [level,Matrix.toLin'_apply,axis,Matrix.mulVec_single]
  simp [Matrix.col,axis]

theorem Flag.law (h : Flag M p s q t) :
    Law (change M) (push (level M p q)).toLinearMap p s q t :=
  fun {_ _ _ _} e => e.transport (fun i => Exposure.vector (h i) (level_apply i))

theorem Flag.equivalence (h : Flag M p s q t) (v : ∑ i, p i = ∑ i, q i) :
    Function.Bijective (level M p q) := by
  have a : Filters (change M).symm q t p s :=
    (h.reverse v).law.filters
  have r : Function.Surjective (level M p q) := by
    intro x
    have k : ∀ i, axis F i ∈ LinearMap.range (level M p q) := by
      intro i
      obtain ⟨z,_,e⟩ := h.law.back a (Exposure.atom q t i)
      refine ⟨firstVec z,?_⟩
      change push _ z = _ at e
      rw [← first_push,e,basisElt,first_atom]
    have m : x = ∑ i, x i • axis F i := by
      ext i; exact (embed_at (f:=id) Function.injective_id x i).symm
    rw [m]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (k i))
  exact ⟨LinearMap.injective_iff_surjective.mpr r,r⟩

end

end

/-! A reversible transfer of all equality components, including the full span of empty and two-axis outputs. -/
section
variable {M L : (I → F) ≃ₗ[F] (I → F)}
variable {a k : I} {v : I → F} {l : ℤ}
variable {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}

abbrev starSpace (F : Type) [Field F] (a : I) :=
  Submodule.span F (stars F a Set.univ)

def Carries (B : Op) (p s q t : I → ℤ) (a k : I) :=
  ∃ E : Op, Law B E.toLinearMap p s q t ∧
    Filters B.symm q t p s ∧ ∀ x, x ∈ starSpace F a ↔ E x ∈ starSpace F k

theorem Carries.chain {j : I} (r : Carries B p s q t a k) (m : Carries E q t u d k j) :
    Carries (B.trans E) p s u d a j := by
  obtain ⟨G,b,c,f⟩ := r
  obtain ⟨H,g,h,y⟩ := m
  exact ⟨G.trans H,b.chain g,h.chain c,fun x => (f x).trans (y _)⟩

variable [Fintype I]

theorem starSpace_iff (a : I) (x : D) :
    x ∈ starSpace F a ↔ ∃ c : F, ∃ v, x = packet a c v := by
  constructor
  · intro e
    exact ⟨_,_,(focus_span a Set.univ e).symm⟩
  · rintro ⟨c,v,rfl⟩
    exact (starSpace F a).add_mem ((starSpace F a).smul_mem _ (Submodule.subset_span (.inl rfl)))
      (in_stars a Set.univ v (by simp))

theorem starSpace_push {z : F} (m : M (axis F a) = z • axis F k) {x : D} (e : x ∈ starSpace F a) :
    change M x ∈ starSpace F k := by
  obtain ⟨c,w,rfl⟩ := (starSpace_iff _ _).mp e
  apply (starSpace_iff _ _).mpr
  refine ⟨c,z • M w,?_⟩
  rw [change_apply,packet,packet,map_add,map_smul,map_one,map_mul,basisElt,basisElt,
    push_gen,push_gen,LinearEquiv.coe_coe,m,map_smul,map_smul,smul_mul_assoc,mul_smul_comm]

theorem anchored {z : F} (h : Flag M p s q t) (m : ∑ i, p i = ∑ i, q i)
    (pin : level M p q (axis F a) = z • axis F k) (f : z ≠ 0) :
    Carries (change M) p s q t a k := by
  let N := LinearEquiv.ofBijective _ (h.equivalence m)
  have r : N.symm (axis F k) = z⁻¹ • axis F a := by
    apply N.injective
    rw [N.apply_symm_apply,map_smul,show N (axis F a) = _ from pin,inv_smul_smul₀ f]
  refine ⟨change N,h.law,(h.reverse m).law.filters,fun x =>
    ⟨starSpace_push (M:=N) pin,fun e => ?_⟩⟩
  have b := starSpace_push (M:=N.symm) r e
  exact (change N).symm_apply_apply x ▸ (show (change N).symm (change N x) ∈ starSpace F a from b)

end

/-! Transfer the pivot after extension and choose a compatible pivot with an arbitrary admissible preference. -/
section
variable [Fintype I] {M L : (I → F) ≃ₗ[F] (I → F)}
variable {a k : I} {v : I → F} {l : ℤ}
variable {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}

namespace PivotAt
variable (r : PivotAt M p s q t a k l)

theorem aligned : level r.tail (stretch p a l) (stretch q k l) (axis F a) =
    M (axis F a) k • axis F k := by
  ext j
  rw [level_apply,r.tail_pivot]
  by_cases h : j = k
  · subst j; simp [stretch,axis,r.price]
  · rw [Pi.smul_apply,show axis F k j = 0 by simp [axis,h],smul_zero]
    split
    next e =>
      by_contra b
      have u := (r.flag _ _ b).1
      have m := r.pos
      simp [stretch,Ne.symm h] at e
      omega
    · rfl

theorem carry (m : ∑ i, p i = ∑ i, q i) :
    Carries (change r.tail) (stretch p a l) s (stretch q k l) t a k :=
  anchored r.after (by rw [total_stretch,total_stretch,m]) r.aligned r.coeff

theorem compose (x : D) :
    change r.tail (change r.pivotMap x) = change M x := by
  induction x using Wedge.induction with
  | scalar c => simp only [change_apply,AlgHom.commutes]
  | add x y h g => rw [map_add,map_add,h,g,map_add]
  | left x y h =>
    simp only [change_apply] at *
    rw [map_mul,push_gen,map_mul,push_gen,h,map_mul,push_gen]
    simp only [tail,LinearEquiv.coe_coe,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

end PivotAt

theorem Flag.choose (h : Flag M p s q t) (v : ∑ i, p i = ∑ i, q i)
    (k : I) (e : 0 < l) (prefer : I → Prop) :
    ∃ a, PivotAt M p s q t a k l ∧
      ((∃ j, prefer j ∧ PivotAt M p s q t j k l) → prefer a) := by
  classical
  by_cases g : ∃ j, prefer j ∧ PivotAt M p s q t j k l
  · obtain ⟨a,i,j⟩ := g
    exact ⟨a,j,fun _ => i⟩
  obtain ⟨σ,r⟩ := h.balanced v
  obtain ⟨a,rfl⟩ := σ.surjective k
  exact ⟨a,⟨h,(r a).2.1.symm,(r a).1,e⟩,fun z => (g z).elim⟩

end

/-! Multiplication by a pivot packet with nonzero constant term acts invertibly and preserves the whole pivot space. -/
section
variable {M L : (I → F) ≃ₗ[F] (I → F)}
variable {a k : I} {v : I → F} {l : ℤ}
variable {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}

theorem repeated (a : I) (v u : I → F) :
    basisElt F a * gen F v * (basisElt F a * gen F u) = 0 := by
  rw [basisElt,← mul_assoc,mul_assoc _ (gen F v),gen_swap v,
      mul_neg,← mul_assoc,gen_self,zero_mul,neg_zero,zero_mul]

theorem packet_mul (a : I) (c d : F) (v u : I → F) :
    packet a c v * packet a d u = packet a (c*d) (c • u + d • v) := by
  rw [packet,packet,packet,add_mul,mul_add,mul_add,repeated,add_zero,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,one_mul,one_mul,mul_smul_comm,mul_one,smul_smul,map_add,map_smul,
    map_smul,mul_add,mul_smul_comm,mul_smul_comm,add_assoc]

theorem packet_reciprocal (a : I) {c : F} (h : c ≠ 0) (v : I → F) :
    packet a c v * packet a c⁻¹ ((-(c⁻¹*c⁻¹)) • v) = 1 := by
  rw [packet_mul,mul_inv_cancel₀ h,smul_smul,mul_neg,← mul_assoc,mul_inv_cancel₀ h,
    one_mul,neg_smul,neg_add_cancel,packet,one_smul,map_zero,mul_zero,add_zero]

def times (y : D) : D →ₗ[F] D where
  toFun x := x*y
  map_add' := fun _ _ => add_mul _ _ _
  map_smul' := fun _ _ => smul_mul_assoc _ _ _

theorem times_inj (a : I) {c : F} (h : c ≠ 0) (v : I → F) :
    Function.Injective (times (packet a c v)) := by
  intro x y e
  change x * _ = y * _ at e
  have q := congrArg (· * packet a c⁻¹ ((-(c⁻¹*c⁻¹)) • v)) e
  simpa only [mul_assoc,packet_reciprocal a h,mul_one] using q

variable [Fintype I]

theorem star_product {x y : D} (u : x ∈ starSpace F a) (v : y ∈ starSpace F a) :
    x*y ∈ starSpace F a := by
  obtain ⟨c,x,rfl⟩ := (starSpace_iff _ _).mp u
  obtain ⟨d,y,rfl⟩ := (starSpace_iff _ _).mp v
  exact (starSpace_iff _ _).mpr ⟨_,_,packet_mul _ _ _ _ _⟩

theorem creation (h : Spin B) (c : vac (B 1) ≠ 0) (r : Filters B p s q t)
    (v : ∀ i, t i % 2 = 1) (k : I) (e : 0 < l) :
    Carries (right h c) (stretch q k l) t (stretch q k l) t k k := by
  obtain ⟨z,ez⟩ := r .nil
  have a := ez.stretch_part v (by decide) k e
  have nz : vac z ≠ 0 := by simpa [ez.scalar.2] using c
  let T := times (focus k z)
  have i : Function.Injective T := times_inj k nz (response (coord F k) z)
  let : FiniteDimensional F D := finite
  let A := LinearEquiv.ofBijective T ⟨i,LinearMap.injective_iff_surjective.mp i⟩
  have law : Law (right h c) A.toLinearMap (stretch q k l) t (stretch q k l) t := by
    intro w b x y m
    rw [right_apply]
    exact (m.product a).change (add_zero _) (add_zero _)
  refine ⟨A,law,law.filters.reverse,fun x => ?_⟩
  have j : focus k z ∈ starSpace F k := (starSpace_iff _ _).mpr ⟨_,_,rfl⟩
  refine ⟨fun g => star_product g j,fun g => ?_⟩
  let y := packet k (vac z)⁻¹ ((-((vac z)⁻¹*(vac z)⁻¹)) • response (coord F k) z)
  have f : y ∈ starSpace F k := (starSpace_iff _ _).mpr ⟨_,_,rfl⟩
  have b := star_product g f
  change x * packet k (vac z) (response (coord F k) z) * y ∈ _ at b
  rw [mul_assoc,show packet k (vac z) _ * y = 1 from packet_reciprocal _ nz _,mul_one] at b
  exact b

end

/-! P.14. Local normalization after an arbitrary threshold-preserving exchange. The equality subspace is transferred isomorphically, with an exact formula also on odd inputs. -/
section
variable [Fintype I] {M L : (I → F) ≃ₗ[F] (I → F)}
variable {a k : I} {v : I → F} {l : ℤ}
variable {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}

def single (a : I) (v : I → F) (A : Form F (I → F)) (x : D) :=
  push (rebase a v) (A.C x)

structure Normal (B : Op) (p s q t : I → ℤ) (a k : I) (l : ℤ)
    (v : I → F) (R : Op) : Prop where
  allowed : Allowed p s a v
  pin : v a = 1
  range : ∀ i, v i ≠ 0 → p i - p a < 2*l
  side : t k = s a
  price : p a = q k
  legal : Legal p s (form B)
  spin : Spin R
  transfer : Carries R (stretch p a l) s (stretch q k l) t a k
  exact : ∀ x, B x = R (single a v (form B) x)

def middle (h : Spin B) (c : vac (B 1) ≠ 0) := LinearEquiv.ofBijective _ (mat_bij h c)

theorem isolate (h : Spin B) (c : vac (B 1) ≠ 0) (r : Filters B p s q t)
    (sum : ∑ i, p i = ∑ i, q i) (odd : ∀ i, t i % 2 = 1)
    (z : PivotAt (middle h c) p s q t a k l) :
    ∃ R : Op, Normal B p s q t a k l (PivotAt.rho (middle h c) p a k l) R := by
  refine ⟨(change z.tail).trans (right h c),
    z.allowed,z.self,?_,z.side,z.price,r.input,
    (changed _).chain (right_spin h c),
    (z.carry sum).chain (creation h c r odd _ z.pos),?_⟩
  · intro i m
    unfold PivotAt.rho at m
    split at m
    · exact (by assumption : 0 ≤ p i - p a ∧ p i - p a < 2*l).2
    · exact (m rfl).elim
  · intro x
    rw [LinearEquiv.trans_apply,right_apply]
    change B x = change z.tail (change z.pivotMap ((form B).C x)) * B 1
    rw [z.compose]
    exact factor h c x

theorem normalize (h : Spin B) (c : vac (B 1) ≠ 0) (r : Filters B p s q t)
    (sum : ∑ i, p i = ∑ i, q i) (odd : ∀ i, t i % 2 = 1)
    (k : I) (e : 0 < l) (prefer : I → Prop) :
    ∃ (a : I) (R : Op), Normal B p s q t a k l (PivotAt.rho (middle h c) p a k l) R ∧
      ((∃ j, prefer j ∧ PivotAt (middle h c) p s q t j k l) → prefer a) := by
  have f : Flag (middle h c) p s q t := r.transfer
  obtain ⟨a,z,b⟩ := f.choose sum k e prefer
  obtain ⟨R,d⟩ := isolate h c r sum odd z
  exact ⟨a,R,d,b⟩

end

end

end Spin

end NR53.Wedge

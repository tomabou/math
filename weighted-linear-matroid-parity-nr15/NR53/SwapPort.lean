import NR53.SwapFull
import NR53.SwapReal

/-! Outside a branch the creation operators commute through every local change. The computed contact and the pivot column vanish across its boundary. -/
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
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

section

def Remote (B : Op) (L : Set I) :=
  ∀ i ∉ L, ∀ x, B (basisElt F i * x) = basisElt F i * B x

namespace Remote

omit [Fintype I] in
theorem chain (f : Remote B L) (g : Remote E L) : Remote (B.trans E) L := by
  intro i e x
  rw [LinearEquiv.trans_apply,f i e,g i e,LinearEquiv.trans_apply]

omit [Fintype I] in
theorem back (f : Remote B L) : Remote B.symm L := by
  intro i e x
  apply B.injective
  rw [B.apply_symm_apply,f i e,B.apply_symm_apply]

omit [Fintype I] in
theorem no_contact (f : Remote B L) (e : i ∉ L) :
    (form B).val (axis F i) = 0 := by
  apply LinearMap.ext
  intro z
  rw [form_apply,show gen F (axis F i) = basisElt F i from rfl,f i e,
    basisElt,map_mul,vac_gen,zero_mul,zero_div]
  rfl

omit [Fintype I] in
theorem column (f : Remote B L) (e : i ∉ L) (u : k ∈ L) : outCol B k i = 0 := by
  have a := f i e 1
  rw [mul_one] at a
  change ((vac (B 1))⁻¹ • firstVec (B (basisElt F i))) k = 0
  rw [a,basisElt,first_gen]
  have p : k ≠ i := by rintro rfl; exact e u
  simp [axis,p]

theorem vanishing (f : Remote B L) (u : k ∈ L) (b : Spin B) (c : vac (B 1) ≠ 0)
    (e : i ∉ L) : PivotAt.rho (middle b c) p a k l i = 0 := by
  unfold PivotAt.rho
  split
  · rw [show middle b c (axis F i) k = 0 from f.column e u,zero_div]
  · rfl

end Remote

end

/-! Closure of the outside-commutation property under normalization. Both the local map and the factor passed upward have the correct support. -/
section
variable {h : v j = 1}
  {δ : I → F}

section

theorem remote_lift (u : j ∈ L) (z : ∀ i ∉ L, A.val (axis F i) = 0)
    (r : ∀ i ∉ L, v i = 0) : Remote (liftAt A j v h) L := by
  intro i e x
  have k : j ≠ i := by rintro rfl;exact e u
  change push (rebase j v) (A.C (gen F (axis F i) * x)) =
    gen F (axis F i) * push (rebase j v) (A.C x)
  rw [A.expand,z _ e,map_zero,LinearMap.zero_apply,add_zero,map_mul,push_gen,rebase_axis]
  simp [offset,r _ e,axis,k]

theorem remote_toggle (s : ∀ i ∈ X, i ∈ L) (u : X.Nodup) (e : Even X.length) :
    Remote (toggle F X) L := by
  intro i d x
  have v : i ∉ X := fun h => d (s i h)
  have a := commute_all X (axis F i,0) x
  rw [swap_basis u,ite_eq_right v,e.neg_one_pow,one_smul] at a
  simpa [act,basisElt] using a

omit [Fintype I] [DecidableEq I] in
theorem even_count (o : ∀ i, s i % 2 = 1) (m : weight s X % 2 = 0) : Even X.length := by
  rw [Nat.even_iff]
  have h : weight s X % 2 = (X.length:ℤ) % 2 := by
    clear m
    induction X with
    | nil => rfl
    | cons i x a =>
      have u := o i
      rw [weight_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      omega
  omega

theorem LocalStep.remote (c : LocalStep A v h E T X Y p s q t k)
    (u : Remote (liftAt A j v h) L) (z : Remote E L)
    (g : ∀ i ∈ X, i ∈ L) (o : j ∈ L) (f : k ∈ L) :
    Remote (reform A v h E X Y) L := by
  have m : ∀ i ∈ Y, i ∈ L := by
    have b := c.boundary
    clear c
    cases b with
    | keep => simp
    | move k _ => simp [o,f]
  refine z.chain (((remote_toggle g c.unique (even_count c.odd c.parity)).back.chain u).chain ?_)
  exact remote_toggle m c.boundary.nodup (even_count c.odd (by rw [← c.grade];exact c.parity))

theorem remote_tail (n : Normal B q t u d a k l δ R)
    (y : Remote B L) (m : a ∈ L) (r : ∀ i ∉ L, δ i = 0) : Remote R L := by
  let H := liftAt (form B) a δ n.pin
  have e : Remote H L := remote_lift m (fun _ i => y.no_contact i) r
  have b : R = H.symm.trans B := by
    apply LinearEquiv.ext
    intro x
    rw [LinearEquiv.trans_apply,n.exact]
    exact congrArg R (H.apply_symm_apply x).symm
  rw [b]
  exact e.back.chain y

end

/-! The returning change of coordinates acts on the star of this child itself, so it can be used at the next boundary. -/
namespace LocalStep
variable (c : LocalStep A v h E T X Y p s q t k)

include c
local notation "B₁" => reform A v h E X Y
local notation "μ" => LinearMap.comp (LinearEquiv.toLinearMap (LinearEquiv.symm (toggle F X))) T
local notation "φ" => LinearEquiv.toLinearMap (toggle F Y)

theorem passes (n : Normal B₁ q t (twist Y p) (twist Y s) a k l δ R)
    (r : Law R U (stretch q a l) t (stretch (twist Y p) k l) (twist Y s))
    (e : 0 < l) (hj : j ∈ L) (hk : k ∈ L)
    (b : Generated M q t)
    (old : (M.map μ).map (peak p A j v) = Submodule.span F (stars F j L))
    (fresh : M.map (peak q (form B₁) a δ) = Submodule.span F (stars F a L)) :
    (Submodule.span F (stars F a L)).map U = Submodule.span F (stars F k L) := by
  rw [← fresh,← c.boundary.full (F:=F) hj hk,← old]
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,c.commute n r b e _ hx⟩
  · rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(c.commute n r b e _ hx).symm⟩

theorem in_block (w : vac (B₁ 1) ≠ 0) (f : Remote B₁ L) (u : k ∈ L)
    (n : Normal B₁ q t (twist Y p) (twist Y s) a k l
      (PivotAt.rho (middle c.spin w) q a k l) R) :
    a ∈ L ∧ Remote R L := by
  have r (i) (m : i ∉ L) : PivotAt.rho (middle c.spin w) q a k l i = 0 :=
    f.vanishing u c.spin w m
  have y : a ∈ L := by
    by_contra e
    exact one_ne_zero (n.pin.symm.trans (r a e))
  exact ⟨y,remote_tail n f y r⟩

end LocalStep

end

/-! Two elementary spanning facts for localizing changes made on a larger set of axes. -/
section

omit [Fintype I] in
theorem term_perm (u : X.Perm Y) : ∃ c : F, term F X = c • term F Y := by
  induction u with
  | nil => exact ⟨1,(one_smul _ _).symm⟩
  | cons i _ ih =>
    obtain ⟨c,a⟩ := ih
    refine ⟨c,?_⟩
    exact (congrArg (basisElt F i * ·) a).trans (mul_smul_comm _ _ _)
  | swap i j l =>
    refine ⟨-1,?_⟩
    change gen F (axis F j) * (gen F (axis F i) * _) = _
    rw [← mul_assoc,gen_swap,neg_mul,mul_assoc,neg_one_smul]
    rfl
  | trans _ _ h g =>
    obtain ⟨c,e⟩ := h
    obtain ⟨d,a⟩ := g
    exact ⟨c*d,by rw [e,a,mul_smul]⟩

omit [Fintype I] in
theorem term_in (u : ∀ i ∈ X, i ∈ L) : OnAxes L (term F X) := by
  induction X with
  | nil => exact .unit
  | cons i X h =>
    exact (h (fun _ y => u _ (List.mem_cons_of_mem _ y))).left (u _ (List.mem_cons_self ..))

theorem entire (z : D) : OnAxes Set.univ z := by
  induction z using Wedge.induction with
  | scalar c => rw [Algebra.algebraMap_eq_smul_one];exact OnAxes.unit.scale _
  | add x y h g => exact h.add g
  | left x v h =>
    have e : v = ∑ i, v i • axis F i := by
      ext i;exact (embed_at (f:=id) Function.injective_id v i).symm
    rw [e,map_sum,Finset.sum_mul]
    have all (S : Finset I) :
        OnAxes Set.univ (∑ i ∈ S,gen F (v i • axis F i)*x) := by
      induction S using Finset.induction_on with
      | empty => rw [sum_empty];exact .zero
      | insert i S n a =>
        rw [sum_insert n,map_smul,smul_mul_assoc]
        exact ((h.left (Set.mem_univ i)).scale _).add a
    exact all _

theorem term_ext (t : ∀ X, T (term F X) = U (term F X)) : T = U := by
  apply LinearMap.ext
  intro z
  have ind (x : D) (hx : OnAxes Set.univ x) (l : List I) :
      T (term F l*x) = U (term F l*x) := by
    induction hx generalizing l with
    | unit => rw [mul_one,t]
    | zero => simp
    | add _ _ h g => rw [mul_add,map_add,map_add,h,g]
    | scale a _ h => rw [mul_smul_comm,map_smul,map_smul,h]
    | @left x i _ _ b =>
      have m := b (l++[i])
      simp only [term,word_append,word,mul_one,mul_assoc] at m
      exact m
  simpa only [term,word,one_mul] using ind z (entire z) []

end

end Spin

end NR53.Wedge

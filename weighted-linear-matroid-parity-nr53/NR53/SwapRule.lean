import NR53.SwapPort

/-! Restricted exterior spaces are preserved by both directions of a local invertible change. -/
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
variable {h : v j = 1}
  {δ : I → F}

def sectionOn (F : Type) [Field F] (L : Set I) : Submodule F (Ext F (I → F)) where
  carrier := {x | OnAxes L x}
  zero_mem' := .zero
  add_mem' := fun h g => h.add g
  smul_mem' := fun a _ h => h.scale a

def WithinAxes (B : Op) (L : Set I) :=
  ∀ ⦃S : Set I⦄, L ⊆ S → ∀ ⦃x : D⦄, OnAxes S x → OnAxes S (B x)

namespace WithinAxes
variable {S : Set I} {H : Set I}
omit [Fintype I] in
theorem chain (r : WithinAxes B L) (t : WithinAxes E L) : WithinAxes (B.trans E) L :=
  by intro S h x v; exact t h (r h v)

omit [Fintype I] in
theorem more (r : WithinAxes B L) (a : L ⊆ H) : WithinAxes B H :=
  by intro S h x v; exact r (a.trans h) v

theorem back (r : WithinAxes B L) : WithinAxes B.symm L := by
  let _ : FiniteDimensional F D := finite
  intro S u x h
  let G := sectionOn F S
  let a : G →ₗ[F] G := B.toLinearMap.restrict (fun _ e => r u e)
  have i : Function.Injective a := by
    intro y z eq
    exact Subtype.ext (B.injective (congrArg Subtype.val eq))
  obtain ⟨y,q⟩ := LinearMap.injective_iff_surjective.mp i ⟨x,h⟩
  have m : B y = x := congrArg Subtype.val q
  rw [← m,B.symm_apply_apply]
  exact y.property

omit [Fintype I] in
theorem turning (e : ∀ i ∈ X, i ∈ L) : WithinAxes (toggle F X) L := by
  intro S u x h
  induction X with
  | nil => exact h
  | cons i X f =>
    have a := f (fun k z => e k (List.mem_cons_of_mem _ z))
    rw [toggle_cons,flip_apply]
    exact (a.left (u (e _ (List.mem_cons_self ..)))).add (a.remove _)

theorem lifting (e : j ∈ L) : WithinAxes (liftAt A j v h) L := by
  intro S u x m
  exact (m.contract A).shear (k:=fun _ => j) (rebase_axis j v) (fun _ _ => u e)

theorem stays (n : Normal B q t u d a k l δ R)
    (y : WithinAxes B L) (m : a ∈ L) : WithinAxes R L := by
  let H := liftAt (form B) a δ n.pin
  have e : WithinAxes H L := lifting m
  have b : R = H.symm.trans B := by
    apply LinearEquiv.ext
    intro x
    rw [LinearEquiv.trans_apply,n.exact]
    exact congrArg R (H.apply_symm_apply x).symm
  rw [b]
  exact chain (back e) y

end WithinAxes

end

/-! Equality terms have the same support restriction as the expression. Reassigning prices and sides off that restriction is harmless. -/
section
variable {p' s' q' t' : I → ℤ}

theorem masked (L : Set I) (z : D) :
    OnAxes L (push (mask F L) z) := by
  have h (x : D) (e : OnAxes Set.univ x) : OnAxes L (push (mask F L) x) := by
    induction e with
    | unit => rw [map_one]; exact .unit
    | zero => rw [map_zero]; exact .zero
    | add _ _ a b => rw [map_add]; exact a.add b
    | scale c _ a => rw [map_smul]; exact a.scale c
    | @left x i _ _ a =>
      rw [map_mul,basisElt,push_gen,mask_axis]
      split
      next v => exact a.left v
      next => rw [map_zero,zero_mul];exact .zero
  exact h z (entire z)

theorem support_of_exposure (h : Exposure p s w b x y) (e : OnAxes L x) : OnAxes L y := by
  classical
  have u := h.transport (q:=p) (r:=s) (f:=mask F L) (g:=mask F L)
    (fun i => by
      rw [mask_axis]
      split
      · exact Exposure.atom _ _ _
      · rw [map_zero]; exact .zero)
  rw [e.masked] at u
  rw [identical h u]
  exact masked _ _

theorem reset_outside (h : Exposure p s w b x y) (e : OnAxes L x)
    (f : ∀ i ∈ L, p i = p' i) (g : ∀ i ∈ L, s i = s' i) :
    Exposure p' s' w b x y := by
  classical
  have u := h.transport (q:=p') (r:=s') (f:=mask F L) (g:=mask F L)
    (fun i => by
      rw [mask_axis]
      split
      next m => rw [f _ m,g _ m];exact Exposure.atom _ _ _
      · rw [map_zero]; exact .zero)
  rwa [e.masked,(support_of_exposure h e).masked] at u

/-! The leading automorphism inherits commutation with all creation operators outside its branch. -/
section

def AgreesAway (p s q t : I → ℤ) (L : Set I) :=
  ∀ i ∉ L, p i = q i ∧ s i = t i

theorem leading_far (r : Law B T p s q t) (f : Remote B L) (a : AgreesAway p s q t L)
    (i) (u : i ∉ L) (x : D) : T (basisElt F i * x) = basisElt F i * T x := by
  let m := LinearMap.mulLeft F (basisElt F i)
  suffices h : T.comp m = m.comp T from LinearMap.congr_fun h x
  apply term_ext
  intro X
  have e := Exposure.of_term (F:=F) p s X
  have z := r (e.left i)
  obtain ⟨c,d⟩ := a i u
  rw [f i u,c,d] at z
  exact identical z ((r e).left i)

omit [Fintype I] in
theorem Remote.product (r : Remote B L) (h : OnAxes Lᶜ x) (z : D) :
    B (x*z) = x * B z := by
  induction h with
  | unit => rw [one_mul,one_mul]
  | zero => rw [zero_mul,zero_mul,map_zero]
  | add _ _ a b => rw [add_mul,map_add,a,b,add_mul]
  | scale c _ a => rw [smul_mul_assoc,map_smul,a,smul_mul_assoc]
  | left h _ a => rw [mul_assoc,r _ h,a,mul_assoc]

omit [Fintype I] in
theorem preserve_stretched (z : AgreesAway p s q t L) (ha : a ∈ L) (hk : k ∈ L) :
    AgreesAway (stretch p a l) s (stretch q k l) t L := by
  intro i u
  have v : a ≠ i := by rintro rfl;exact u ha
  have w : k ≠ i := by rintro rfl;exact u hk
  simp only [stretch,ite_eq_right v,ite_eq_right w,sub_left_inj]
  exact z i u

end

/-! A filtered local isomorphism can be extended over the rest of the forest at any prices or sides, provided these are unchanged off its own block. -/
section

structure Rule (B : Op) (T : D →ₗ[F] D) (L : Set I) (p s q t : I → ℤ) : Prop where
  law : Law B T p s q t
  support : WithinAxes B L
  away : AgreesAway p s q t L
  remote : Remote B L

namespace Rule
variable (r : Rule B T L p s q t)
  (a₀ : ∀ i ∈ L, p i = p' i ∧ s i = s' i)
  (b₀ : ∀ i ∈ L, q i = q' i ∧ t i = t' i)
  (g : AgreesAway p' s' q' t' L)
include r a₀ b₀ g

omit [Fintype I] [DecidableEq I] r a₀ b₀ g in
theorem reweight (X : List I) (p q : I → ℤ) (v : ∀ i ∈ X, p i = q i) :
    weight p X = weight q X := by
  rw [weight,weight,List.map_congr_left v]

theorem word (X : List I) :
    Exposure q' t' (weight p' X) (weight s' X) (B (term F X)) (T (term F X)) := by
  induction X using WellFounded.induction (measure (fun l : List I => l.length)).wf with
  | h X ih =>
    by_cases e : ∀ i ∈ X, i ∈ L
    · have u := r.law (Exposure.of_term (F:=F) p s X)
      rw [reweight _ p p' (fun i h => (a₀ i (e i h)).1),
        reweight _ s s' (fun i h => (a₀ i (e i h)).2)] at u
      exact reset_outside u (r.support (Set.Subset.refl _) (term_in e))
        (fun i h => (b₀ i h).1) (fun i h => (b₀ i h).2)
    push Not at e
    obtain ⟨i,m,z⟩ := e
    have eq := List.perm_cons_erase m
    have l : (X.erase i).length < X.length := by
      have h := eq.length_eq
      rw [List.length_cons] at h
      omega
    have u := ih (X.erase i) l
    obtain ⟨c,hc⟩ := term_perm (F:=F) eq
    have d (f : I → ℤ) : weight f X = weight f (i :: X.erase i) := (eq.map f).sum_eq
    rw [d p',d s',weight_cons,weight_cons,(g i z).1,(g i z).2,hc,map_smul,map_smul]
    refine Exposure.scale c ?_
    change Exposure _ _ _ _ (B (basisElt F i * _)) (T (basisElt F i * _))
    rw [r.remote i z,leading_far r.law r.remote r.away i z]
    exact u.left i

theorem change : Rule B T L p' s' q' t' := by
  refine ⟨?_,r.support,g,r.remote⟩
  intro w b x y h
  replace h := h.polys
  induction h with
  | zero => rw [map_zero,map_zero];exact .zero
  | add _ _ e f => rw [map_add,map_add];exact e.add f
  | scale c _ e => rw [map_smul,map_smul];exact e.scale c
  | leaf X _ m v =>
    have e := r.word a₀ b₀ g X
    rw [v] at e
    split
    next h => exact e.change h rfl
    next h => rw [map_zero];exact e.up (lt_of_le_of_ne m h)

end Rule

end

end

/-! Disjoint toggles commute with the whole child operator, including its nonzero vacuum correction. -/
section

omit [Fintype I] in
theorem cut_miss (y : OnAxes L x) (e : i ∉ L) : cut (coord F i) x = 0 := by
  have h : cut (coord F i) x = cut (0 : Dual F V) x := by
    apply y.cut_eq
    intro j m
    have u : i ≠ j := by rintro rfl; exact e m
    simp [coord,axis,u]
  rw [h,map_zero,LinearMap.zero_apply]

theorem away_cut (f : Remote B L) (s : WithinAxes B L) (e : i ∉ L) (x : D) :
    B (cut (coord F i) x) = cut (coord F i) (B x) := by
  suffices u : B.toLinearMap.comp (cut (coord F i)) =
    (cut (coord F i)).comp B.toLinearMap from LinearMap.congr_fun u x
  apply term_ext
  intro X
  change B (cut (coord F i) (term F X)) = cut (coord F i) (B (term F X))
  induction X using WellFounded.induction (measure (fun l : List I => l.length)).wf with
  | h X ih =>
    by_cases v : ∀ j ∈ X, j ∈ L
    · have z := term_in (F:=F) v
      rw [cut_miss z e,cut_miss (s (Set.Subset.refl _) z) e,map_zero]
    push Not at v
    obtain ⟨j,m,z⟩ := v
    have eq := List.perm_cons_erase m
    have l : (X.erase j).length < X.length := by
      have h := eq.length_eq
      rw [List.length_cons] at h
      omega
    have u := ih (X.erase j) l
    obtain ⟨c,hc⟩ := term_perm (F:=F) eq
    rw [hc,map_smul,map_smul,map_smul,map_smul]
    congr 1
    have t (x : D) : cut (coord F i) (basisElt F j * x) =
        coord F i (axis F j) • x - basisElt F j * cut (coord F i) x := cut_gen _ _ _
    rw [show term F (j :: X.erase j) = basisElt F j * term F (X.erase j) from rfl,
      t,map_sub,map_smul,f j z,f j z,t,u]

theorem away_toggle (f : Remote B L) (s : WithinAxes B L)
    (e : ∀ i ∈ X, i ∉ L) (x : D) :
    B (toggle F X x) = toggle F X (B x) := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    have v := e _ (List.mem_cons_self ..)
    rw [toggle_cons,toggle_cons,flip_apply,flip_apply,map_add,f i v,away_cut f s v,
      ih (fun _ h => e _ (List.mem_cons_of_mem _ h))]

end

end Spin

end NR53.Wedge

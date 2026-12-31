import NR53.SwapStar
import NR53.SpinColumn
import NR53.TightUnique
import NR53.OpenProof
import NR53.MaskWedge

/-! The linear equality map of one local contact and a pivot shear. It applies to all inputs of even side grade. -/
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

def liftAt (A : Form F V) (j : I) (v : I → F) (e : v j = 1) :=
  assembled A (shear j v e)

def atPrice (p : I → ℤ) (j : I) (v : I → F) (i : I) :=
  if p j = p i then v i else 0

def peak (p : I → ℤ) (A : Form F V) (j : I) (v : I → F) : D →ₗ[F] D :=
  (focus j).comp ((push (rebase j (atPrice p j v))).toLinearMap.comp (exactForm p A).C)

theorem lift_spin (A : Form F V) (j : I) (v : I → F) (e : v j = 1) :
    Spin (liftAt A j v e) :=
  (paired _).chain (changed _)

theorem lift_filter (h : Legal p s A) (g : Allowed p s j v) (e : v j = 1) :
    Filters (liftAt A j v e) p s p s := by
  intro w b x y r
  exact ⟨_,(r.contract h.zero_slack).rebase_at g
    (show ∀ i, atPrice p j v i = _ from fun _ => rfl)⟩

theorem lifted (h : Legal p s A) (g : Allowed p s j v) (r : Exposure p s w b x y)
    (o : ∀ i, s i % 2 = 1) (c : b % 2 = 0) (e : 0 < l) :
    Exposure (stretch p j l) s w b (single j v A x) (peak p A j v y) :=
  ((r.contract h.zero_slack).rebase_at g (g:=atPrice p j v) (fun _ => rfl)).stretch_part o c j e

def Pure (F : Type) [Field F] (p s : I → ℤ) (y : Ext F (I → F)) :=
  ∃ (w b : ℤ) (x : Ext F (I → F)), Exposure p s w b x y ∧ b % 2 = 0

def Generated (M : Submodule F D) (p s : I → ℤ) :=
  M ≤ Submodule.span F {y | Pure F p s y}

omit [Fintype I] in
theorem generated_real {P₀ : FamilyOut F I} {Z : Set (Ext F (I → F))}
    (h : Realizes p s P₀ Z) : Generated (Submodule.span F Z) p s := by
  unfold Generated
  rw [← h.span]
  apply Submodule.span_mono
  rintro y ⟨w,b,x,f⟩
  exact ⟨w,b,x,h.bound f⟩

end

/-! One bottom-up P.14 step. Boundary weights agree before stretching. The incoming map is the combination of the children's residual factors. -/
section
variable {h : v j = 1}
  {δ : I → F}

def reform (A : Form F V) (v : I → F) (h : v j = 1) (E : Op)
    (X Y : List I) : Op :=
  E.trans (pivot (liftAt A j v h) X Y)

structure LocalStep (A : Form F V) (v : I → F) (h : v j = 1) (E : Op) (T : D →ₗ[F] D)
    (X Y : List I) (p s q t : I → ℤ) (k : I) : Prop where
  contact : Legal p s A
  allowed : Allowed p s j v
  child : Spin E
  near : Law E T q t (twist X p) (twist X s)
  cost : weight p X = weight p Y
  grade : weight s X = weight s Y
  parity : weight s X % 2 = 0
  unique : X.Nodup
  boundary : Boundary j Y k
  odd : ∀ i, s i % 2 = 1
  nextOdd : ∀ i, t i % 2 = 1
  value : ∑ i, q i = ∑ i, twist X p i

namespace LocalStep
variable (c : LocalStep A v h E T X Y p s q t k)
include c

theorem filters : Filters (reform A v h E X Y) q t (twist Y p) (twist Y s) :=
  c.near.filters.chain ((lift_filter c.contact c.allowed h).pivoted c.unique
    c.boundary.nodup c.cost c.grade)

theorem spin : Spin (reform A v h E X Y) :=
  c.child.chain (pivot_spin (lift_spin A j v h) X Y)

theorem total : ∑ i, q i = ∑ i, twist Y p i := by
  rw [c.value,total_twist _ c.unique,total_twist _ c.boundary.nodup,c.cost]

theorem normalize_at (r : vac (reform A v h E X Y 1) ≠ 0)
    (e : 0 < l) (prefer : I → Prop) :
    let B := reform A v h E X Y
    let m := middle c.spin r
    ∃ (a : I) (R : Op), Normal B q t (twist Y p) (twist Y s) a k l (PivotAt.rho m q a k l) R ∧
      ((∃ b, prefer b ∧ PivotAt m q t (twist Y p) (twist Y s) b k l) → prefer a) := by
  apply normalize c.spin r c.filters c.total _ k e prefer
  intro i
  unfold twist
  have g := c.odd i
  split <;> omega

end LocalStep

end

/-! For a pivot change only surjectivity on the old star is needed. Both candidate stars have the same dimension. -/
section

theorem equal_rank (ha : a ∈ L) (hj : j ∈ L) :
    Module.finrank F (Submodule.span F (stars F a L)) ≤
      Module.finrank F (Submodule.span F (stars F j L)) := by
  let _ : FiniteDimensional F D := finite (F:=F) (I:=I)
  by_cases e : j = a
  · rw [e]
  have g : Boundary j [j,a] a := .move _ e
  rw [← g.full (F:=F) hj ha]
  exact Submodule.finrank_map_le _ _

theorem full_of_surjection (ha : a ∈ L) (hj : j ∈ L)
    (sub : M ≤ Submodule.span F (stars F a L))
    (sur : Submodule.span F (stars F j L) ≤ M.map T) :
    M = Submodule.span F (stars F a L) := by
  let _ : FiniteDimensional F D := finite (F:=F) (I:=I)
  refine Submodule.eq_of_le_of_finrank_le sub ((equal_rank ha hj).trans ?_)
  exact (Submodule.finrank_mono sur).trans (Submodule.finrank_map_le _ _)

omit [Fintype I] in
theorem Generated.extend (z : Generated M p s)
    (h : ∀ x, Pure F p s x → T x = U x) : ∀ x ∈ M, T x = U x := by
  intro x g
  replace g := z g
  induction g using Submodule.span_induction with
  | mem x v => exact h x v
  | zero => simp
  | add x y _ _ r t => rw [map_add,map_add,r,t]
  | smul c x _ v => rw [map_smul,map_smul,v]

end

/-! On every leading term the pivoted branch and the normalized branch agree after the residual change of coordinates. -/
section
variable {h : v j = 1}
  {δ : I → F}
namespace LocalStep
variable (c : LocalStep A v h E T X Y p s q t k)

include c
local notation "B₁" => reform A v h E X Y
local notation "μ" => LinearMap.comp (LinearEquiv.toLinearMap (LinearEquiv.symm (toggle F X))) T
local notation "φ" => LinearEquiv.toLinearMap (toggle F Y)

omit c [Fintype I] in
theorem unchanged (e : Boundary j Y k) (p : I → ℤ) (l : ℤ) :
    weight (stretch p j l) Y = weight p Y := by
  cases e with
  | keep => rfl
  | move k g => simp [stretch,g]

theorem earlier (m : Exposure q t w b x y) (z : b % 2 = 0) (e : 0 < l) :
    Exposure (stretch (twist Y p) k l) (twist Y s) w b
      (B₁ x) (φ (peak p A j v (μ y))) := by
  have u := unturned (c.near m) c.unique
  have r := c.parity
  have g := lifted c.contact c.allowed u c.odd (by omega) e
  have f := turned g c.boundary.nodup
  rw [c.boundary.stretch,unchanged c.boundary,← c.cost,← c.grade,
      add_sub_cancel_right,add_sub_cancel_right] at f
  exact f

theorem commute (n : Normal B₁ q t (twist Y p) (twist Y s) a k l δ R)
    (r : Law R U (stretch q a l) t (stretch (twist Y p) k l) (twist Y s))
    (b : Generated M q t) (e : 0 < l) (y) (hy : y ∈ M) :
    φ (peak p A j v (μ y)) = U (peak q (form B₁) a δ y) := by
  refine b.extend (T:=(φ).comp ((peak p A j v).comp μ))
    (U:=U.comp (peak q (form B₁) a δ)) ?_ _ hy
  rintro z ⟨w,f,x,m,u⟩
  have old := c.earlier m u e
  rw [n.exact] at old
  exact identical old (r (lifted n.legal n.allowed m c.nextOdd u e))

end LocalStep
end

/-! A local equality image is contained in the star of its own axes. -/
theorem localized (hj : j ∈ L) (hx : OnAxes L x) :
    focus j x ∈ Submodule.span F (stars F j L) := by
  classical
  rw [← masked_focus hx hj,focus_def,map_add,map_smul,map_one,map_mul,
    basisElt,push_gen,push_gen,mask_axis,ite_eq_left hj]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl)))
    (in_stars j L _ ?_)
  intro i u
  simp [mask,Hubs.restrictAxes,u]

theorem peak_sub (hj : j ∈ L) (m : ∀ x ∈ M, OnAxes L x) :
    M.map (peak p A j v) ≤ Submodule.span F (stars F j L) := by
  rintro _ ⟨x,g,rfl⟩
  exact localized hj (((m x g).contract (exactForm p A)).shear
    (k:=fun _ => j) (rebase_axis j (atPrice p j v)) (fun _ _ => hj))

/-! P.14. Surjectivity of the leading star, including its vacuum, survives the contact change and a different pivot. -/
section
variable {h : v j = 1}
  {δ : I → F}
namespace LocalStep
variable (c : LocalStep A v h E T X Y p s q t k)

include c
local notation "B₁" => reform A v h E X Y
local notation "μ" => LinearMap.comp (LinearEquiv.toLinearMap (LinearEquiv.symm (toggle F X))) T
local notation "φ" => LinearEquiv.toLinearMap (toggle F Y)

theorem full (n : Normal B₁ q t (twist Y p) (twist Y s) a k l δ R)
    (e : 0 < l) (hj : j ∈ L) (hk : k ∈ L) (ha : a ∈ L)
    (b : Generated M q t) (loc : ∀ y ∈ M, OnAxes L y)
    (old : ((M.map μ).map (peak p A j v)) = Submodule.span F (stars F j L)) :
    M.map (peak q (form B₁) a δ) = Submodule.span F (stars F a L) := by
  obtain ⟨H,r,_,_⟩ := n.transfer
  refine full_of_surjection (T:=H.toLinearMap) ha hk (peak_sub ha loc) ?_
  rw [← c.boundary.full (F:=F) hj hk,← old]
  rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,(c.commute n r b e x hx).symm⟩

end LocalStep
end

end Spin

end NR53.Wedge

import NR53.TidyPivot

/-! Read a physical contact and a coordinate column directly from the one- and two-axis actions of a saved branch. -/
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
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {Dₐ Dᵦ : Matrix I I F} {d₀ d₁ : I → I → F}

section

structure Samples (L : Set I) (B : Op) (d : I → I → F) (M : Matrix I I F) : Prop where
  axis_at : ∀ i ∈ L, B (basisElt F i) = gen F (d i)
  pair_at : ∀ i ∈ L, ∀ j ∈ L, B (basisElt F i * basisElt F j) =
    gen F (d i) * gen F (d j) + M i j • (1 : D)

omit [Fintype I] in
theorem Confined.fixed (r : Confined B L) (u : OnAxes Lᶜ x) : B x = x := by
  have h := r.remote.product u 1
  rwa [r.one,mul_one] at h

omit [Fintype I] in
theorem Confined.simple (r : Confined B L) (v : i ∈ L) :
    OnAxes L (B (basisElt F i)) :=
  r.inside (Set.Subset.refl _) (by simpa using (OnAxes.unit (S:=L) (F:=F)).left v)

omit [Fintype I] in
theorem Confined.keep (r : Confined B L) (v : i ∉ L) : B (basisElt F i) = basisElt F i := by
  have m := r.remote i v 1
  rwa [r.one,mul_one] at m

omit [Fintype I] in
theorem Confined.across (r : Confined B L) (v : Confined E J)
    (d : Disjoint L J) (m : i ∈ L) (n : j ∈ J) {w : I → F}
    (a : B (basisElt F i) = gen F w) :
    (B.trans E) (basisElt F i * basisElt F j) = B (basisElt F i) * E (basisElt F j) := by
  have g : OnAxes Jᶜ (B (basisElt F i)) := (r.simple m).more
    (fun _ e => Set.disjoint_left.mp d e)
  have y : B (basisElt F i * basisElt F j) = B (basisElt F i) * basisElt F j := by
    rw [basisElt,basisElt,gen_swap,map_neg]
    change -(B (basisElt F j * basisElt F i)) = B (basisElt F i) * basisElt F j
    rw [r.remote j (Set.disjoint_left.mp d.symm n),a,basisElt,gen_swap,neg_neg]
  rw [LinearEquiv.trans_apply,y,v.remote.product g]

end

/-! The displayed contact entries follow from contraction on two inputs. This same identity handles the final projection. -/
section

theorem Samples.up (u : Samples L B d₀ Dₐ)
    (d : ∀ i ∈ L, d₁ i = rebase j v (d₀ i))
    (a : ∀ i ∈ L, ∀ k ∈ L, Dᵦ i k = K.val (d₀ i) (d₀ k) + Dₐ i k) :
    Samples L (B.trans (liftAt K j v h)) d₁ Dᵦ := by
  constructor
  · intro i m
    rw [LinearEquiv.trans_apply,d _ m,u.axis_at _ m]
    change push (rebase j v) (K.C (gen F _)) = _
    rw [K.atom,push_gen]
  · intro i m k n
    rw [LinearEquiv.trans_apply,d _ m,d _ n,u.pair_at _ m _ n,a _ m _ n]
    change push (rebase j v) (K.C _) = _
    rw [map_add,map_smul,K.one,K.two,Algebra.algebraMap_eq_smul_one,
      map_add,map_add,map_mul,push_gen,push_gen,map_smul,map_smul,map_one,add_smul,add_assoc]

omit [Fintype I] in
theorem Samples.project (u : Samples L B d₀ Dₐ) (e : B 1 = 1) (K : Form F V)
    (m : i ∈ L) (n : j ∈ L) :
    physical (forestForm K B) i j = K.val (d₀ i) (d₀ j) + Dₐ i j := by
  change (form (B.trans (pairing K))).val (axis F i) (axis F j) = _
  rw [form_apply,LinearEquiv.trans_apply,LinearEquiv.trans_apply,e,pairing_apply,pairing_apply,K.one,map_one,div_one]
  change vac (K.C (B (basisElt F i * basisElt F j))) = _
  rw [u.pair_at _ m _ n,map_add,map_smul,K.one,K.two,Algebra.algebraMap_eq_smul_one]
  simp

end

end Spin

end NR53.Wedge

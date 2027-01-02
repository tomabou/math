import NR15.Trace.Axes

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Trace
open NR53 NR53.Phys Matrix Finset Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  [DecidableEq I] [DecidableEq V] {A B C : Matrix I I F} {c x y : I → F}
  {j : I} {p s : I → ℤ} {a : I → I} {d : ℕ}
  {D : Trail V} {i k : I}
  {w : I → ℤ} {root : I → I} {m : V → F}
  {M : Matrix I I F → Matrix I I F} {T : Board F I E V}

/-! A complete union of leaves is closed under both the primal and
the inverse transpose transformations. Thus old private pairs may
be dropped by a rectangular pullback, without choosing coordinates. -/
variable {J : Type} [Fintype J] {tag : J → J} {f : J → I}

structure Closed (root : I → I) (tag : J → J) (f : J → I) : Prop where
  inj : Function.Injective f
  same : ∀ j k, root (f j) = root (f k) → tag j = tag k
  entire : ∀ j i, root i = root (f j) → ∃ k, i = f k

def inject (F : Type) [Field F] (f : J → I) : (J → F) →ₗ[F] (I → F) where
  toFun := embed f
  map_add' x y := by simp [embed,add_smul,sum_add_distrib]
  map_smul' r x := by simp [embed,smul_sum,mul_smul]

namespace Closed
variable (r : Closed root tag f) {L : (I → F) ≃ₗ[F] (I → F)}
include r

theorem support (u : Stays root L) (x : J → F) :
    embed f (L (embed f x) ∘ f) = L (embed f x) := by
  refine embed_back r.inj _ fun i h => u i _ fun k a => embed_out (fun j e => ?_) x
  obtain ⟨m,b⟩ := r.entire j i (a.symm.trans (congrArg root e))
  exact h m b

theorem restrict (u : Stays root L) (x : I → F) :
    L (embed f (x ∘ f)) ∘ f = L x ∘ f := by
  funext j
  apply sub_eq_zero.mp
  change L _ (f j) - L _ (f j) = 0
  rw [← Pi.sub_apply,← map_sub]
  apply u
  intro i g
  obtain ⟨k,rfl⟩ := r.entire j i g
  rw [Pi.sub_apply,embed_at r.inj]
  exact sub_self _

def along (L : (I → F) ≃ₗ[F] (I → F)) (u : Stays root L) (v : Stays root L.symm) :
    (J → F) ≃ₗ[F] (J → F) where
  toFun x := L (inject F f x) ∘ f
  invFun x := L.symm (inject F f x) ∘ f
  left_inv x := by
    change L.symm (embed f (L (embed f x) ∘ f)) ∘ f = _
    rw [r.support u,L.symm_apply_apply]
    exact funext (embed_at r.inj x)
  right_inv x := by
    change L (embed f (L.symm (embed f x) ∘ f)) ∘ f = _
    rw [r.support v,L.apply_symm_apply]
    exact funext (embed_at r.inj x)
  map_add' x y := by rw [map_add,map_add]; rfl
  map_smul' a x := by rw [map_smul,map_smul]; rfl

theorem stays (u : Stays root L) :
    Stays tag (fun x => L (embed f x) ∘ f) := by
  intro j x h
  apply u
  intro i g
  obtain ⟨k,rfl⟩ := r.entire j i g
  rw [embed_at r.inj]
  exact h _ (r.same _ _ g)

def axes (r : Closed root tag f) (U : Axes F root) : Axes F tag where
  vec := r.along _ U.goes U.comes
  cov := r.along _ U.coGoes U.coComes
  goes := r.stays U.goes
  comes := r.stays U.comes
  coGoes := r.stays U.coGoes
  coComes := r.stays U.coComes
  pairing x y := by
    change (U.cov (embed f y) ∘ f) ⬝ᵥ (U.vec (embed f x) ∘ f) = _
    rw [← dot_embed,r.support U.goes,U.pairing,dot_embed,
      show embed f y ∘ f = y from funext (embed_at r.inj y)]

theorem cov (U : Axes F root) (x : I → F) :
    (r.axes U).cov (x ∘ f) = U.cov x ∘ f := r.restrict U.coGoes x

theorem vec (U : Axes F root) (x : I → F) :
    (r.axes U).vec (x ∘ f) = U.vec x ∘ f := r.restrict U.goes x

end Closed

theorem action_sub (A : Matrix I I F) (f : J → I) (x : J → F) :
    (A *ᵥ embed f x) ∘ f = A.submatrix f f *ᵥ x :=
  funext fun j => dot_embed f (A (f j)) x

def SameGraph (A B : Matrix I I F) (U : Axes F root) :=
  ∀ x, B *ᵥ U.vec x = U.cov (A *ᵥ x)

theorem SameGraph.restrict {U : Axes F root} (q : SameGraph A B U) (r : Closed root tag f) :
    SameGraph (A.submatrix f f) (B.submatrix f f) (r.axes U) := by
  intro x
  rw [← action_sub,← action_sub,r.cov]
  change (_ *ᵥ embed f (U.vec (embed f x) ∘ f)) ∘ f = _
  rw [r.support U.goes,q]

end NR15.Trace

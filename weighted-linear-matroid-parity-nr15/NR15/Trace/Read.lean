import NR15.Trace.Model
import NR53.WireArrange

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

theorem Carries.finish (u : Carries T B x y) (p : I → ℤ) :
    Through (T.finish p B).names (T.finish p B).mat x y := by
  change Through T.names.grow (stopper (T.mat + plug T.port B) 0 0) x y
  apply Through.grow
  have z : biv (0 : V → F) 0 = 0 := sub_self _
  rw [z,add_zero]
  exact u

variable {r b h : ℕ}

theorem Through.read {Z : FieldBook F I E V} (u : Through Z.names Z.mat x y)
    (f : Fin r × Bool ≃ I) (d : Fin h ≃ E) :
    Through (Z.read f d).names (Z.read f d).mat (x ∘ f) (y ∘ f) := by
  obtain ⟨z,a,l,q⟩ := u
  exact ⟨z,fun i => a _,fun i => l _,fun k i => q _ _⟩

variable {J L : Type} [Fintype J] [Fintype L] {e : J → I} {f : L → V}
    {N : Names I E V} {N' : Names J E L} {K : Matrix V V F}

/-- All auxiliary pairs are retained and omitted real axes carry
zero *input*. No assertion about the output on omitted axes is used. -/
theorem Through.restrict (u : Through N K x y) (inj : Function.Injective f)
    (a : ∀ j, f (N'.first j) = N.first (e j))
    (b : ∀ k c, f (N'.extra k c) = N.extra k c)
    (h : ∀ i, (∀ j, i ≠ e j) → x i = 0) :
    Through N' (K.submatrix f f) (x ∘ e) (y ∘ e) := by
  obtain ⟨z,zi,zo,zq⟩ := u
  have zero : ∀ i, (∀ j, i ≠ f j) → z i = 0 := by
    intro i g
    obtain ⟨j,rfl⟩ := N.surjective i
    rcases j with j | ⟨k,c⟩
    · change z (N.first j) = _
      rw [zi]
      refine h _ (fun l r => ?_)
      subst j
      exact g _ (a l).symm
    exact (g _ (b k c).symm).elim
  have m := action_sub K f (z ∘ f)
  rw [embed_back inj _ zero] at m
  refine ⟨z ∘ f,?_,?_⟩
  · intro j
    rw [Function.comp_apply,a,zi];rfl
  rw [← m]
  exact ⟨fun j => by rw [Function.comp_apply,a,zo];rfl,
    fun k c => by rw [Function.comp_apply,b,zq]⟩

def PortGraph (N : Names I E V) (K : Matrix V V F) (A : Matrix I I F) :=
  ∀ x, Through N K x (A *ᵥ x)

theorem PortGraph.restrict (u : PortGraph N K A) (inj : Function.Injective f)
    (v : Function.Injective e)
    (a : ∀ j, f (N'.first j) = N.first (e j))
    (b : ∀ k c, f (N'.extra k c) = N.extra k c) :
    PortGraph N' (K.submatrix f f) (A.submatrix e e) := by
  intro z
  have t := (u (embed e z)).restrict inj a b (fun _ g => embed_out g z)
  rwa [action_sub,show embed e z ∘ e = z from funext (embed_at v z)] at t

def changed {root : I → I} (A : Matrix I I F) (U : Axes F root) :=
  LinearMap.toMatrix' (U.cov.toLinearMap.comp (A.mulVecLin.comp U.vec.symm.toLinearMap))

theorem same (U : Axes F root) (A : Matrix I I F) :
    SameGraph A (changed A U) U := by
  intro x
  simp [changed,LinearMap.toMatrix'_mulVec]

theorem Carries.graph {U : Axes F root}
    (u : ∀ x, Carries T B (U.vec x) (U.cov (A *ᵥ x))) (p : I → ℤ) :
    PortGraph (T.finish p B).names (T.finish p B).mat (changed A U) := by
  intro y
  obtain ⟨x,rfl⟩ := U.vec.surjective y
  rw [same]
  exact (u x).finish p

theorem PortGraph.read {Z : FieldBook F I E V} (u : PortGraph Z.names Z.mat A)
    (f : Fin r × Bool ≃ I) (d : Fin h ≃ E) :
    PortGraph (Z.read f d).names (Z.read f d).mat (A.submatrix f f) := by
  intro y
  have q := (u (embed f y)).read (Z:=Z) f d
  rwa [action_sub,show embed f y ∘ f = y from funext (embed_at f.injective y)] at q

end NR15.Trace

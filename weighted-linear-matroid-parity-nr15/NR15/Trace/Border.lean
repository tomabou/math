import NR15.Trace.Restrict
import NR15.Tier.Principal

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

open NR15.Tier
variable {U : Axes F root}

theorem SameGraph.symm (q : SameGraph A B U) : SameGraph B A U.inv := by
  intro x
  change A *ᵥ U.vec.symm x = U.cov.symm (B *ᵥ x)
  apply U.cov.injective
  rw [← q, U.vec.apply_symm_apply,U.cov.apply_symm_apply]

theorem SameGraph.trans {V : Axes F root} (q : SameGraph A B U)
    (u : SameGraph B C V) : SameGraph A C (U.thenUse V) := by
  intro x
  change C *ᵥ V.vec (U.vec x) = V.cov (U.cov (A *ᵥ x))
  rw [u,q]

def joined (U : Axes F root) : (Option I → F) →ₗ[F] (Option I → F) where
  toFun x := cons (x none) (U.vec (x ∘ some))
  map_add' x y := by
    rw [show (x+y) ∘ some = x ∘ some + y ∘ some from rfl,map_add]
    funext i
    cases i <;> rfl
  map_smul' r x := by
    rw [show (r • x) ∘ some = r • (x ∘ some) from rfl,map_smul]
    funext i
    cases i <;> rfl

theorem joined_at (U : Axes F root) (t : F) (x : I → F) :
    joined U (cons t x) = cons t (U.vec x) := rfl

theorem joined_left (U : Axes F root) (z : Option I → F) :
    joined U.inv (joined U z) = z := by
  obtain ⟨t,x,rfl⟩ := Skew.split z
  change cons t (U.vec.symm (U.vec x)) = _
  rw [U.vec.symm_apply_apply]

theorem joined_right (U : Axes F root) (z : Option I → F) :
    joined U (joined U.inv z) = z := by
  obtain ⟨t,x,rfl⟩ := Skew.split z
  change cons t (U.vec (U.vec.symm x)) = _
  rw [U.vec.apply_symm_apply]

def UnionOf (root : I → I) (s : Set (Option I)) :=
  ∀ i k, root i = root k → (some i ∈ s ↔ some k ∈ s)

theorem SameGraph.forward {s : Set (Option I)} (q : SameGraph A B U) (r : UnionOf root s)
    (c : I → F) (z : Option I → F) (h : padded (border A c) s z) :
    padded (border B (U.cov c)) s (joined U z) := by
  obtain ⟨t,x,rfl⟩ := Skew.split z
  rw [joined_at]
  obtain ⟨e,b⟩ := h
  rw [action] at b
  constructor
  · rintro (_|i) m
    · exact e none m
    exact U.goes i x fun j d => e (some j) (fun u => m ((r _ _ d).mp u))
  rw [action,q,U.pairing,← map_smul,← map_sub]
  rintro (_|i) m
  · exact b none m
  exact U.coGoes i _ fun j d => b (some j) ((r _ _ d).mpr m)

theorem SameGraph.kernel {s : Set (Option I)} (q : SameGraph A B U) (r : UnionOf root s)
    (c : I → F) : OnKernel (padded (border A c) s) (padded (border B (U.cov c)) s)
      (joined U) (joined U.inv) := by
  refine ⟨q.forward r c,?_,fun z _ => joined_left _ z,fun z _ => joined_right _ z⟩
  have b := q.symm.forward r (U.cov c)
  rw [show U.inv.cov (U.cov c) = c from U.cov.symm_apply_apply c] at b
  exact b

end NR15.Trace

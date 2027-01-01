import Solve

/-! # The residual transfer for a rectangular pencil

Use a generalized inverse of the numerical matrix A at the current
point. All maps may be rectangular. The proof of the rank test works
also when the initial rank is zero.
-/

open Filter
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {I F Y Z : Type*} [Field F]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

def rk (A : Y →ₗ[F] Z) := Module.finrank F (LinearMap.range A)

def Pivot (A : Y →ₗ[F] Z) (G : Z →ₗ[F] Y) := ∀ y, A (G (A y)) = A y

theorem hasPivot (A : Y →ₗ[F] Z) : ∃ G, Pivot A G := by
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
    A.range_rangeRestrict
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective A.range.subtype
    (LinearMap.ker_eq_bot.mpr A.range.subtype_injective)
  refine ⟨r ∘ₗ l,?_⟩
  intro y
  have h : l (A y) = A.rangeRestrict y :=
    LinearMap.congr_fun hl (A.rangeRestrict y)
  rw [LinearMap.comp_apply,h]
  exact congrArg Subtype.val (LinearMap.congr_fun hr (A.rangeRestrict y))

/-- Factored update U X L. -/
structure Update (I F Y Z : Type*) [Field F] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] where
  U : Space I F →ₗ[F] Z
  L : Y →ₗ[F] Space I F

namespace Update
variable (s : Update I F Y Z) (A : Y →ₗ[F] Z) (G : Z →ₗ[F] Y) (x : I → F)

def delta := s.U ∘ₗ X x ∘ₗ s.L
def pencil := A + s.delta x

theorem eval (y : Y) : s.pencil A x y = A y + s.U (X x (s.L y)) := rfl

@[simp] theorem pencil_zero : s.pencil A 0 = A := by
  apply LinearMap.ext
  intro y
  simp [eval]

theorem pencil_add (z : I → F) : s.pencil A (z+x) = s.pencil (s.pencil A z) x := by
  apply LinearMap.ext
  intro y
  simp only [eval,X_add,LinearMap.add_apply,map_add,add_assoc]

theorem pencil_smul (t : F) : s.pencil A (t • x) = A + t • s.delta x := by
  apply LinearMap.ext
  intro y
  rw [eval,X_smul,LinearMap.smul_apply,map_smul]
  rfl

def core : Net I F where
  C := -(s.L ∘ₗ G ∘ₗ s.U)
  a := 0
  b := 0

def outMap := (LinearMap.id - A ∘ₗ G) ∘ₗ s.U
def inMap := s.L ∘ₗ (LinearMap.id - G ∘ₗ A)

def entry (a : Z →ₗ[F] F) (b : Y) : Net I F where
  C := (s.core G).C
  a := a ∘ₗ s.outMap A G
  b := s.inMap A G b

def response := (s.core G).R x ∘ₗ s.inMap A G

def reduced := A + s.U ∘ₗ s.response A G x

def schur := s.outMap A G ∘ₗ s.response A G x

theorem entry_h (a : Z →ₗ[F] F) (b : Y) :
    (s.entry A G a b).h x = a (s.schur A G x b) := rfl

theorem out_eval (w : Space I F) : s.outMap A G w = s.U w - A (G (s.U w)) := rfl
theorem in_eval (y : Y) : s.inMap A G y = s.L (y - G (A y)) := rfl
theorem reduced_eval (y : Y) : s.reduced A G x y = A y + s.U (s.response A G x y) := rfl

variable {s A G x}

theorem response_eq (ok : (s.core G).OK x) (y : Y) (A : Y →ₗ[F] Z) :
    s.response A G x y =
      X x (s.L y - s.L (G (s.reduced A G x y))) := by
  have h := Net.R_solve ok (s.inMap A G y)
  change s.response A G x y = X x (s.L (y - G (A y)) +
    -(s.L (G (s.U (s.response A G x y))))) at h
  rw [reduced_eval,map_add,map_add,← sub_sub,sub_eq_add_neg (s.L y - _),← map_sub]
  exact h

theorem kernel_iff (ok : (s.core G).OK x) (A : Y →ₗ[F] Z) (y : Y) :
    s.pencil A x y = 0 ↔ s.reduced A G x y = 0 := by
  constructor
  · intro eq
    rw [eval] at eq
    have solve : s.response A G x y = X x (s.L y) := by
      apply Net.R_unique ok
      change X x (s.L y) = X x (s.L (y - G (A y)) + -(s.L (G (s.U (X x (s.L y))))))
      rw [eq_neg_of_add_eq_zero_left eq,map_neg,sub_neg_eq_add,map_add s.L,add_neg_cancel_right]
    rw [reduced_eval,solve]
    exact eq
  · intro eq
    have solve := response_eq ok y A
    rw [eq,map_zero,map_zero,sub_zero] at solve
    rwa [eval,← solve,← reduced_eval]

theorem rk_reduced [FiniteDimensional F Y] (ok : (s.core G).OK x) (A : Y →ₗ[F] Z) :
    rk (s.pencil A x) = rk (s.reduced A G x) := by
  have h : LinearMap.ker (s.pencil A x) = LinearMap.ker (s.reduced A G x) := by
    ext y
    exact kernel_iff ok A y
  have t := LinearMap.finrank_range_add_finrank_ker (s.pencil A x)
  rw [h] at t
  exact Nat.add_right_cancel (t.trans
    (LinearMap.finrank_range_add_finrank_ker (s.reduced A G x)).symm)

theorem range_sub (s : Update I F Y Z) (x : I → F) (piv : Pivot A G) :
    A.range ≤ (s.reduced A G x).range := by
  rintro _ ⟨y,rfl⟩
  refine ⟨G (A y),?_⟩
  rw [reduced_eval, response, LinearMap.comp_apply, in_eval, piv, sub_self,
      map_zero,map_zero,map_zero,add_zero]

theorem schur_eq (s : Update I F Y Z) (x : I → F) (piv : Pivot A G) (y : Y) :
    s.schur A G x y = s.reduced A G x y - A (G (s.reduced A G x y)) := by
  rw [schur,LinearMap.comp_apply,out_eval,reduced_eval,map_add,map_add,piv]
  abel

theorem range_eq (s : Update I F Y Z) (x : I → F) (piv : Pivot A G) :
    A.range = (s.reduced A G x).range ↔ s.schur A G x = 0 := by
  constructor
  · intro eq
    apply LinearMap.ext
    intro y
    have hy : s.reduced A G x y ∈ A.range := eq.symm ▸ LinearMap.mem_range_self _ _
    obtain ⟨u,hu⟩ := hy
    rw [s.schur_eq x piv,← hu,piv,sub_self]
    rfl
  · intro h
    apply le_antisymm (s.range_sub x piv)
    rintro _ ⟨y,rfl⟩
    have e := s.schur_eq x piv y
    rw [h,LinearMap.zero_apply,eq_comm,sub_eq_zero] at e
    exact ⟨_,e.symm⟩

theorem rank_test [FiniteDimensional F Y] (piv : Pivot A G) (ok : (s.core G).OK x) :
    rk A < rk (s.pencil A x) ↔ s.schur A G x ≠ 0 := by
  rw [rk_reduced ok,ne_eq,← s.range_eq x piv]
  have le := s.range_sub x piv
  unfold rk
  constructor
  · intro lt e
    rw [e] at lt
    exact (lt_irrefl _ lt)
  · exact fun ne => lt_of_le_of_ne (Submodule.finrank_mono le)
      (fun e => ne (Submodule.eq_of_le_of_finrank_eq le e))

end Update
end SymbolicRank


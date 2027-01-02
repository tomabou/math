import NR53.DuoFold

/-! The six past records tested by a successful rewrite cannot cross a boundary between disjoint subforests. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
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
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
namespace Fold
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}
variable {m : I} {f₀ : I → F}
variable {R S : Four F}
variable {a₀ b₀ : I}
variable {r₀ r₁ u₀ : ℤ}
variable [DecidableEq F]

omit [Fintype I] in
theorem splice_apart (a : Slip F I) (r : a.center ∈ a.domain) (x : a.domain ⊆ L)
    (m : Under J ys) (e : Disjoint L J) (xs : List (Slip F I)) :
    spliceTwo a (xs++ys) = spliceTwo a xs ++ ys := by
  have h (b) (u : b ∈ ys) : b.domain ≠ a.domain :=
    fun z => Set.disjoint_left.mp e (x r) ((m b u).2 (z.symm ▸ r))
  cases xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      have p : ¬Fits a b ys := fun t => h b (List.mem_cons_self ..) t.2.2.2.1
      simp [spliceTwo,p]
  | cons b xs =>
    rw [List.cons_append,spliceTwo,spliceTwo]
    by_cases u : 5 ≤ xs.length
    · have f : Fits a b (xs++ys) ↔ Fits a b xs := by
        have y : 5 ≤ (xs++ys).length := by rw [List.length_append];omega
        simp only [Fits,List.take_append_of_le_length u,y,u]
      simp only [f,List.take_append_of_le_length u,List.drop_append_of_le_length u]
      split <;> simp
    have n : ¬Fits a b xs := fun t => u t.1
    have q : ¬Fits a b (xs++ys) := by
      intro g
      cases ys with
      | nil => exact n (by simpa using g)
      | cons c ys =>
        refine h c (List.mem_cons_self ..) (g.2.2.2.2 c ?_)
        rw [List.take_append]
        apply List.mem_append_right
        obtain ⟨t,b⟩ : ∃ t, 5-xs.length = t+1 := ⟨5-xs.length-1,by omega⟩
        rw [b,List.take_succ_cons]
        exact List.mem_cons_self ..
    simp [n,q]

omit [Fintype I] in
theorem short_append (l : Under L xs) (m : Under J ys) (e : Disjoint L J) :
    short (xs++ys) = short xs ++ short ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨r,x⟩ := l a (List.mem_cons_self ..)
    rw [List.cons_append,short,short,ih (fun b t => l b (List.mem_cons_of_mem _ t))]
    exact splice_apart _ r x (short_under m) e _
end Fold
end Spin
end NR53.Wedge

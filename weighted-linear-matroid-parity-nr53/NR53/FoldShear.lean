import NR53.ReachKeep
import NR53.PrintPick

/-! Two consecutive operations on the same support with the same
pivot compose to one shear. A strictly later shear has no effect on
the initial leading part, including in characteristic two. -/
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

def splice (j : I) (v v' : I → F) (i : I) := v i + v' i - axis F j i

theorem unit (e : v j = 1) (b : v' j = 1) : splice j v v' j = 1 := by
  simp [splice,e,b,axis]

theorem same_map (e : v' j = 1) (x : I → F) :
    rebase j v' (rebase j v x) = rebase j (splice j v v') x := by
  ext i
  by_cases q : i = j
  · subst i
    rw [rebase_same,rebase_same]
    change v' ⬝ᵥ (x + (v ⬝ᵥ x - x j) • axis F j) = (v+v'-axis F j) ⬝ᵥ x
    rw [dotProduct_add,dotProduct_smul,dot_axis,e,smul_eq_mul,mul_one,
      sub_dotProduct,add_dotProduct,axis_dot]
    abel
  · rw [rebase_other q,rebase_other q,rebase_other q]

theorem allowed (b : Allowed p s j v) (g : Allowed (stretch p j l) s j v') (e : 0 < l) (u : v' j = 1) :
    Allowed p s j (splice j v v') ∧ atPrice p j (splice j v v') = atPrice p j v := by
  have f (i) (a : j ≠ i) (h : v' i ≠ 0) : p j < p i ∧ s j = s i := by
    obtain ⟨b,c⟩ := g i h
    simp only [stretch,↓reduceIte,ite_eq_right a] at b
    exact ⟨by omega,c⟩
  constructor
  · intro i r
    by_cases a : j = i
    · subst i;exact ⟨le_rfl,rfl⟩
    by_cases z : v' i = 0
    · exact b i (by simpa [splice,axis,a,z] using r)
    exact ⟨(f i a z).1.le,(f i a z).2⟩
  · ext i
    unfold atPrice
    split
    next h₀ =>
      by_cases a : j = i
      · subst i
        simp [splice,axis,u]
      have z : v' i = 0 := by_contra (fun r => (f i a r).1.ne h₀)
      simp [splice,z,axis,a]
    rfl

/-! A list in reverse postorder describes the pin table. Combining
successive levels is purely local and changes just the top slot. -/
section

structure Slip (F I : Type) where
  domain : Set I
  center : I
  bottom : ℤ
  width : ℤ
  values : I → F

variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}

def Joins (a b : Slip F I) := a.center = b.center ∧ a.domain = b.domain

def joined (a b : Slip F I) : Slip F I :=
  ⟨b.domain,b.center,b.bottom,b.width + a.width,splice b.center b.values a.values⟩

def insert (a : Slip F I) : List (Slip F I) → List (Slip F I)
  | [] => [a]
  | b::ys => if Joins a b then joined a b::ys else a::b::ys

def fold : List (Slip F I) → List (Slip F I)
  | [] => []
  | a::xs => insert a (fold xs)

def Under (L : Set I) (xs : List (Slip F I)) :=
  ∀ b ∈ xs, b.center ∈ b.domain ∧ b.domain ⊆ L

omit [Fintype I] in
theorem below (m : Under L xs) : Under L (fold xs) := by
  induction xs with
  | nil => exact m
  | cons a xs ih =>
    have h := ih (fun b t => m b (List.mem_cons_of_mem _ t))
    rw [fold,insert.eq_def]
    split
    · simpa [Under] using m a (List.mem_cons_self ..)
    next b t e =>
      rw [e] at h
      have z := m a (List.mem_cons_self ..)
      split
      · intro c g
        rcases List.mem_cons.mp g with rfl|r
        · exact h b (List.mem_cons_self ..)
        exact h _ (List.mem_cons_of_mem b r)
      · intro c g
        rcases List.mem_cons.mp g with rfl|r
        · exact z
        exact h _ r

omit [Fintype I] in
theorem side_by_side (l : Under L xs) (m : Under J ys) (e : Disjoint L J) :
    fold (xs++ys) = fold xs ++ fold ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,fold,fold,ih (fun b t => l b (List.mem_cons_of_mem _ t))]
    cases fold xs with
    | nil =>
      simp only [List.nil_append,insert,List.singleton_append]
      cases g : fold ys with
      | nil => rfl
      | cons b t =>
        have u := below m
        rw [g] at u
        have z := l a (List.mem_cons_self ..)
        have v := u b (List.mem_cons_self ..)
        have n : ¬Joins a b := by
          intro h
          exact Set.disjoint_left.mp e (z.2 z.1) (h.1.symm ▸ v.2 v.1)
        simp [n]
    | cons b t => simp only [List.cons_append,insert];split <;> simp

end

/-! A unary level has zero contact matrix. On the full exterior algebra
its action can be incorporated into the lower level on the same pivot. -/
section

theorem no_contacts (off : ∀ i ∉ L, K.val (axis F i) = 0)
    (cross : ∀ i k, i ∈ L → k ∈ L → K.val (axis F i) (axis F k) = 0) :
    K.val = 0 := by
  apply (Pi.basisFun F I).ext
  intro i
  rw [Pi.basisFun_apply]
  change K.val (axis F i) = 0
  by_cases y : i ∈ L
  · apply (Pi.basisFun F I).ext
    intro k
    rw [Pi.basisFun_apply]
    change K.val (axis F i) (axis F k) = 0
    by_cases l : k ∈ L
    · exact cross i k y l
    · rw [K.skew,off _ l]; simp
  exact off _ y

omit [Fintype I] [DecidableEq I] in
theorem empty_C (z : K.val = 0) (x : D) : K.C x = x := by
  induction x using Wedge.induction with
  | scalar => simp
  | add _ _ a b => rw [map_add,a,b]
  | left _ _ h => rw [K.expand,z,h];simp

theorem push_splice (u : v' j = 1) (x : D) :
    push (rebase j v') (push (rebase j v) x) = push (rebase j (splice j v v')) x := by
  induction x using Wedge.induction with
  | scalar => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | add _ _ a b => rw [map_add,map_add,map_add,a,b]
  | left _ _ h => simp only [map_mul,push_gen,h,same_map u]

theorem single_splice (z : K.val = 0) (u : v' j = 1) (x : D) :
    single j v' K (single j v A x) = single j (splice j v v') A x := by
  rw [single,single,single,empty_C z,push_splice u]

theorem fold_lifts (z : K.val = 0) (h : v j = 1) (u : v' j = 1) :
    (A₀.trans (liftAt A j v h)).trans (liftAt K j v' u) =
      A₀.trans (liftAt A j (splice j v v') (unit h u)) := by
  apply LinearEquiv.ext
  intro x
  exact single_splice z u (A₀ x)

end

end Fold
end Spin

end NR53.Wedge

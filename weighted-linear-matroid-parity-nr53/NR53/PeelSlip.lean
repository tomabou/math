import NR53.LeadFull

/-! Separate records supported on just one real pair. At the new leaf, their price increments keep the sum of the prices on the two legs. -/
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

def Tiny (L : Set I) : Prop := ∃ i j, L = {i,j}

def tiny (a : Slip F I) := decide (Tiny a.domain)
def twos (xs : List (Slip F I)) := xs.filter tiny
def broad (xs : List (Slip F I)) := xs.filter (fun a => !(tiny a))

def partFee (i : I) (a : Slip F I) :=
  if i ∈ a.domain then if a.center = i then a.width else -a.width else 0

def changeBy (xs : List (Slip F I)) (i : I) := (xs.map (partFee i)).sum
def posted (xs : List (Slip F I)) (π : I → ℤ) := fun i => π i + changeBy (twos xs) i

omit [Fintype I] in
theorem empty_post (π : I → ℤ) : posted ([] : List (Slip F I)) π = π := by
  ext i;simp [posted,changeBy,twos]

omit [Fintype I] in
theorem no_change (u : Under L xs) (h : i ∉ L) : changeBy (twos xs) i = 0 := by
  unfold changeBy
  apply List.sum_eq_zero
  intro y v
  obtain ⟨b,e,rfl⟩ := List.mem_map.mp v
  exact ite_eq_right (fun m => h ((u _ (List.mem_filter.mp e).1).2 m))

omit [Fintype I] in
theorem posted_left (v : Under J ys) (e : Disjoint L J) (h : i ∈ L) :
    posted (ys ++ xs) π i = posted xs π i := by
  have q := no_change v (Set.disjoint_left.mp e h)
  simp only [posted,twos,changeBy,List.filter_append,List.map_append,List.sum_append] at q ⊢
  rw [q,zero_add]

omit [Fintype I] in
theorem posted_right (v : Under L xs) (e : Disjoint L J) (h : i ∈ J) :
    posted (ys ++ xs) π i = posted ys π i := by
  have q := no_change v (Set.disjoint_left.mp e.symm h)
  simp only [posted,twos,changeBy,List.filter_append,List.map_append,List.sum_append] at q ⊢
  rw [q,add_zero]

omit [Fintype I] in
theorem only_two (t : Tiny L) (u : SingleZone L xs) : twos xs = xs ∧ broad xs = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    have m : tiny a = true := decide_eq_true (u a (List.mem_cons_self ..) ▸ t : Tiny a.domain)
    have y := ih (fun b v => u b (List.mem_cons_of_mem _ v))
    simp [twos,broad,m] at y ⊢
    exact y

omit [Fintype I] in
theorem change_same (u : SingleZone L xs) (g : i ∈ L) : changeBy xs i = shift i xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have y := ih (fun b v => u b (List.mem_cons_of_mem _ v))
    simp only [changeBy,partFee,List.map_cons,List.sum_cons,u a (List.mem_cons_self ..),
      ite_eq_left g,shift] at y ⊢
    rw [y,add_comm]

end Fold
end Spin
end NR53.Wedge

import NR15.Root.MdSilent
import NR15.Root.MdFace
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



variable {start : V → ℕ} {C : Matrix (Fin n) (Fin n) F}


variable {J : Set (Fin n)}
theorem axis_sum (x : Fin n → F) : ∑ i, x i • axis F i = x := Contacts.expand x

def Tint (E : Op) (χ : Fin n → ℤ) :=
  ∀ i j, mat E (axis F i) j ≠ 0 → χ j = χ i

theorem Tint.thenOp (t : Tint G₀ χ) (s : Tint G₁ χ) (x : Spin G₀) (y : G₀ 1 = 1) :
    Tint (G₀.trans G₁) χ := by
  intro i j h
  rw [unit_mat x y,LinearMap.comp_apply,← axis_sum (mat G₀ (axis F i)),
    map_sum,Finset.sum_apply] at h
  obtain ⟨k,_,u⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at u
  exact (s k j (right_ne_zero_of_mul u)).trans (t i k (left_ne_zero_of_mul u))

theorem Tint.base : Tint (LinearEquiv.refl F _) χ := by
  intro i j h
  by_contra r
  have p : j ≠ i := fun e => r (congrArg χ e)
  rw [old_axis (confined_id _ ∅) (Set.notMem_empty _)] at h
  simp [axis,p] at h

theorem Tint.lift {i : Fin n} {v : Fin n → F} {h : v i = 1} (z : Allowed π χ i v) :
    Tint (liftAt H i v h) χ := by
  intro a b x
  rw [lift_mat,LinearEquiv.coe_coe,shear_apply] at x
  by_cases e : b = i
  · subst b
    rw [rebase_same,dot_axis] at x
    exact (z a x).2
  rw [rebase_other e] at x
  by_contra r
  have p : b ≠ a := fun e => r (congrArg χ e)
  simp [axis,p] at x

theorem Tint.relabel (t : Tint G₀ χ) (u : Confined G₀ J) (m : ∀ i ∈ J, χ i = χ₂ i) :
    Tint G₀ χ₂ := by
  intro i j h
  by_cases e : j = i
  · rw [e]
  have a : i ∈ J := by
    by_contra w
    rw [old_axis u w] at h
    simp [axis,e] at h
  have b : j ∈ J := by
    by_contra w
    rw [Circuit.previous_row u j w] at h
    simp [axis,e] at h
  rw [← m i a,← m j b,t i j h]

theorem Tint.real (m : Built r₀ β π τ χ Q A₀) : Tint A₀ χ := by
  induction m with
  | void | pair => exact .base
  | merge a _ _ u v => exact u.thenOp v a.operator a.confined.one
  | raise a _ _ b _ _ _ _ _ u => exact u.thenOp (.lift b) a.operator a.confined.one
  | adjust a _ e u => exact u.relabel a.confined (fun i h => (e i h).2.2)

theorem Tint.active (m : Upper.Build r₀ c θ π τ χ Q A₀) : Tint A₀ χ := by
  induction m with
  | real a => exact .real a
  | cut => exact .base
  | merge a _ _ u v => exact u.thenOp v a.operator a.confined.one
  | raise a _ _ b _ _ _ _ _ u => exact u.thenOp (.lift b) a.operator a.confined.one
  | adjust a _ e u => exact u.relabel a.confined (fun i h => (e i h).2.2.1)

theorem right_fix (x : Fin n → F) (u : Confined G₀ J) (m : ∀ i ∈ J, x i = 0) :
    mat G₀ x = x := by
  conv_lhs => rw [← axis_sum x,map_sum]
  refine Eq.trans (sum_congr rfl (fun j _ => ?_)) (axis_sum x)
  by_cases e : j ∈ J
  · rw [m j e,zero_smul,map_zero]
  rw [map_smul,old_axis u e]

theorem Silent.action (q : Silent μ θ π χ Γ start time cards o c S₀ Q A₀)
    (h : Freeze Γ time cards π π₁ ρ) (odd : ∀ i, χ i % 2 = 1)
    (e : g ∈ S₀) (j : Fin n) (p : j ∈ (Γ g).zone) :
    mat A₀ (axis F j) = mat (cards g).operator (axis F j) := by
  induction q with
  | void => simp at e
  | chosen k t =>
    obtain rfl := mem_singleton.mp e
    rfl
  | @merge o c d S T P Q G H l r _ z x y =>
    have a := (l.kept h odd).clean.build
    have b := (r.kept h odd).clean.build
    rw [unit_mat a.operator a.confined.one,LinearMap.comp_apply]
    rcases mem_union.mp e with w|w
    · have t := (l.zone j).mpr ⟨g,w,p⟩
      apply Eq.trans _ (x w)
      apply right_fix _ b.confined
      intro i v
      have f := Set.disjoint_left.mp z.symm v
      rw [Circuit.previous_row a.confined i f]
      simp [axis,show i ≠ j from fun e => f (e ▸ t)]
    have t := (r.zone j).mpr ⟨g,w,p⟩
    rw [old_axis a.confined (Set.disjoint_left.mp z.symm t)]
    exact y w

theorem Locked.frozen (a : Locked κ θ π χ Γ slot time cards o c d univ τ Q A₀)
    (q : Silent μ θ π χ Γ start time cards 0 a₁ univ Q' A₁)
    (h : Freeze Γ time cards π π₁ ρ) (odd : ∀ i, χ i % 2 = 1)
    (fit : FitsInside d.full A₀ C) :
    Frozen a.ledger (fun g => (cards g).operator) C (mat A₁) := by
  have b := (q.kept h odd).clean.build
  refine ⟨?_,fun g i t => q.action h odd (mem_univ g) i t,?_,Tint.active b⟩
  · intro i t
    exact old_axis b.confined (fun m => by
      obtain ⟨g,_,v⟩ := (q.zone i).mp m
      exact t g v)
  intro g i p j r
  exact (a.fits odd fit (mem_univ g) i j ⟨p,r⟩).symm

end NR53.Wedge.Spin.Deferred.Nested

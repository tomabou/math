import NR15.Tier.SvStamp
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}

variable {P₀ P₁ : FamilyOut F I} {α β : Spin.Structure I} {π : I → ℤ} {r₀ : Bool}

variable {Y : Set I} {g : Spin B} {g' : Spin E}

theorem Local.nz_add (h : Local M L) (k : Local N J) (u : M ≠ 0) (a : Disjoint L J) :
    M + N ≠ 0 := by
  intro e
  apply u
  apply LinearMap.ext
  intro p
  exact h.left_zero k a (by rw [e];rfl)

theorem Local.nil_add (h : Local M L) (k : Local N J)
    (u : ∀ p, M (M p) = 0) (v : ∀ p, N (N p) = 0) (a : Disjoint L J) :
    ∀ p, (M+N) ((M+N) p) = 0 := by
  intro p
  rw [LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,u,v,h.skip (k.sits p) a,
    k.skip (h.sits p) a.symm,zero_add,zero_add]

theorem Mark.add (h : Mark M L S) (k : ∀ p, N (N p) = 0)
    (m : Local M L) (n : Local N J) (a : Disjoint L J)
    (s : Scene S P₀ L) (t : Scene T P₁ J) : Mark (M+N) (L∪J) (products S T) :=
  ⟨m.nz_add n h.nz a,m.nil_add n h.nil k a,h.spur.merge m n a s.sits t.sits⟩

def select (d e : ℤ) (N : Endo) : Endo := if d = e then N else 0

@[simp] theorem select_id (d : ℤ) (N : Endo) : select d d N = N := ite_eq_left rfl

theorem Stamp.choose (h : Stamp Y L g s S d N) (a : d ≤ e) :
    Degree s s (shift g (proj (L ∩ Y))) e (select d e N) ∧
    Local (select d e N) L ∧ (∀ x ∈ S, Guard (select d e N) x) ∧
    (0 < e → ∀ p, (select d e N) ((select d e N) p) = 0) := by
  rcases a.eq_or_lt with rfl|u
  · rw [select_id]
    exact ⟨h.degree,h.loc,h.guarded,fun m => (h.wet m).nil⟩
  rw [select,ite_eq_right u.ne]
  exact ⟨h.degree.weaken u,Local.zero,fun _ _ => Guard.zero _,fun _ _ => rfl⟩

theorem Stamp.major (h : Stamp Y L g s S d N) (u : Stamp Y J g' s T e N')
    (a : Disjoint L J) (l₁ : Scene S P₀ L) (l₂ : Scene T P₁ J) (r : 0 < max d e) :
    Mark (select d (max d e) N + select e (max d e) N') (L∪J) (products S T) := by
  rcases le_total d e with q|q
  · obtain ⟨_,m,_,k⟩ := h.choose q
    rw [max_eq_right q] at r ⊢
    rw [select_id,add_comm,Set.union_comm,products_comm l₁]
    exact (u.wet r).add (k r) u.loc m a.symm l₂ l₁
  obtain ⟨_,m,_,k⟩ := u.choose q
  rw [max_eq_left q] at r ⊢
  rw [select_id]
  exact (h.wet r).add (k r) h.loc m a l₁ l₂

end NR15.Radius

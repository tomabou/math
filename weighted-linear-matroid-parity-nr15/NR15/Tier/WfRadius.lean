import NR15.Tier.WfSlice
import NR15.Tier.WaDistance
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

variable {W G : Matrix I I F} {C : Form F (I → F)} {R : (I → F) ≃ₗ[F] (I → F)}


def blank (s : I → ℤ) (L : Set I) (l : ℤ) (i : I) := if i ∈ L then s i else l

theorem blank_legal (a : Legal s t A) (u : ∀ i, s i ≤ l) : Legal (blank s L l) t A := by
  intro i j z
  obtain ⟨b,c⟩ := a i j z
  refine ⟨?_,c⟩
  dsimp only [blank];have := u i;have := u j;split_ifs <;> omega

theorem blank_stamp (a : Stamp Y J g s S d N) (r : Slice g L) (v : Y ⊆ L) :
    Stamp Y J g (blank s L l) S d N :=
{a with degree := by exact a.degree.adjust (((proj_local _).more (Set.inter_subset_right.trans v)).conj r)
                          (fun i h => (ite_eq_left h).symm)}

def Here (L : Set I) (s t : I → ℤ) (G : Matrix I I F) (d : ℤ) :=
  ∀ i j, G i j ≠ 0 → (i ∈ L ↔ j ∈ L) ∧ (j ∈ L → s j ≤ t i + d)

theorem Here.one (e : Here L s t G d) (q : 0 ≤ d) :
    OneSide (blank s L l) (blank t L l) G d := by
  intro i j z
  obtain ⟨h,k⟩ := e i j z
  dsimp only [blank]
  simp only [h]
  split
  next m => exact k m
  omega

theorem local_limit (h : Built r₀ α π s t P₀ B) (p : Paired Y α)
    (old : α.zone = Set.univ) (q : Legal s t A)
    {s' t' π' : I → ℤ} {r' : Bool}
    (u : Built r' β π' s' t' P₁ E) (m : Paired Y β)
    (fresh : β.zone = Set.univ) (w : Legal s' t' C)
    (z : forestForm A B = forestForm C E)
    (k : IsUnit W) (v : ∀ x, Wᵀ *ᵥ mat E x = mat B x) (b : 0 ≤ d)
    (r : Closed L α) (r₁ : Closed L β) (y : Y ⊆ L)
    (a : Here L s s' W d) (a' : Here L s' s W⁻¹ d) :
    radius Y α ≤ radius Y β + 2*d := by
  obtain ⟨l,e⟩ := Finite.bddAbove_range (fun i => max (s i) (s' i))
  obtain ⟨g,_,_,_,h₀⟩ := build h p
  obtain ⟨f,_,_,_,u₀⟩ := build u m
  have x := (blank_stamp (l:=l) u₀ (closed_slice u r₁ f) y).complete fresh
    (blank_legal w (fun i => (le_max_right _ _).trans (e (Set.mem_range_self i))))
  have hn := u₀.nonneg
  have t : Window (blank s L l) (blank s' L l) W d := ⟨k,a.one b,a'.one b⟩
  exact (blank_stamp (l:=l) h₀ (closed_slice h r g) y).limit old
    (blank_legal q (fun i => (le_max_left _ _).trans (e (Set.mem_range_self i)))) (by omega)
    (t.measure (g:=g) (g':=f) h.confined.one u.confined.one z v x)

end NR15.Radius


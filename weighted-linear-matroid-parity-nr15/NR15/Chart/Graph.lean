import NR53.PivotMeaning
import NR15.Tier.Pivot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

/-! The graph invariant behind an ordinary principal pivot. Signs follow
the numerical equations of Spin. A basic coordinate contributes y
and a nonbasic one contributes -x. The pair of minus signs in the
exchange is therefore essential to the formula. -/
abbrev Axis (p : ℕ) := Fin p × Bool
abbrev Form (F : Type) (p : ℕ) := Matrix (Axis p) (Axis p) F

def coeff (J : Selection p) (x y : Axis p → F) : Axis p → F :=
  fun i => if i.1 ∈ J then y i else -x i

def units (a : Layout p S n) (y : Fin n → F) (i : Fin r) : F :=
  if h : i ∈ S then y (a.unit ⟨i,h⟩) else 0

def Balance (A : Mat F r p) (J : Selection p) (a : Layout p S n)
    (B : Matrix (Fin n) (Fin n) F) :=
  ∀ z, (∀ i, (∀ j, i ≠ a.leg j) → (∀ j, i ≠ a.unit j) → z i = 0) →
    A *ᵥ coeff J (z ∘ a.leg) ((B *ᵥ z) ∘ a.leg) + units a (B *ᵥ z) = 0

def Represents (A : Mat F r p) (J : Selection p) (M : Form F p) :=
  ∀ x, A *ᵥ coeff J x (M *ᵥ x) = 0

theorem leg (a : Layout p S n) (V : Selection p) (T : Selection r) (i : Axis p) :
    a.leg i ∈ a.used V T ↔ i.1 ∈ V := by
  rw [Layout.used,List.mem_append,a.real,a.single]
  constructor
  · rintro (⟨k,h,b,g⟩|⟨k,_,e⟩)
    · rwa [a.pair g]
    exact (a.apart i k e.symm).elim
  exact fun h => .inl ⟨_,h,i.2,rfl⟩

theorem unit (a : Layout p S n) (V : Selection p) (T : Selection r) (i : ↥S) :
    a.unit i ∈ a.used V T ↔ i.val ∉ T := by
  rw [Layout.used,List.mem_append,a.real,a.single]
  constructor
  · rintro (⟨k,_,b,g⟩|⟨k,q,e⟩)
    · exact (a.apart _ i g.symm).elim
    rwa [← a.inj e]
  exact fun h => .inr ⟨_,h,rfl⟩

theorem pivot_coeff (q : Tier.Pivot B C (a.used V T)) (J : Selection p) (x : Fin n → F) :
    coeff J (Tier.readPivot (a.used V T) C x ∘ a.leg)
      ((B *ᵥ Tier.readPivot (a.used V T) C x) ∘ a.leg) =
    coeff (J ∆ V) (x ∘ a.leg) ((C *ᵥ x) ∘ a.leg) := by
  funext i
  simp only [coeff,Function.comp_apply,q.graph]
  by_cases t : i.1 ∈ V <;> by_cases k : i.1 ∈ J <;>
    simp [Tier.readPivot,leg,mem_symmDiff,k,t]

/-- Restrict to a new set of axis names after a pivot. No discarded
column can contribute to the remaining product. -/
structure Retains (a : Layout p S n) (b : Layout p T m) (e : Fin m → Fin n) : Prop where
  inj : Function.Injective e
  old : T ⊆ S
  pairs : ∀ i, e (b.leg i) = a.leg i
  stays : ∀ i : ↥T, e (b.unit i) = a.unit ⟨i.val,old i.property⟩

end NR15.Chart

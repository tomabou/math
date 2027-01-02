import NR15.Root.HiBoundary
import NR53.ResetValid

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical
namespace Tuning
open NR53 NR53.Branched NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Branched.Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop
variable {δ : Gap (Fin n)}

variable {δ' : Gap (Fin m)} {q' : Fin m → ℤ}

def reroute (τ : Reprice.Task (Ordinary.Name p S) m) (i : Fin m) :=
  if dummyRow τ i then mate τ i else i

theorem reroute_unit (τ : Reprice.Task (Ordinary.Name p S) m) (j : ↥S) :
    reroute τ ((layout τ).unit j) = (layout τ).unit j :=
  ite_eq_right (unit_active τ j)

theorem reroute_gate {j : Fin m} {i : ↥S} (u : j = Units τ i ∨ j = gate τ i) :
    reroute τ j = Units τ i := by
  rcases u with rfl|rfl
  · exact reroute_unit _ _
  rw [reroute,ite_eq_left (show dummyRow τ _ from ⟨_,rfl⟩),mate_gate]

theorem Bounded.clean (h : Bounded δ' q' M) (τ : Reprice.Task (Ordinary.Name p S) m) :
    Bounded (δ'.pull (reroute τ)) (maskFee τ q') (mute τ M) := by
  intro i j v
  rw [mute_at] at v
  split at v
  · contradiction
  next k =>
    obtain ⟨b,c⟩ := not_or.mp k
    simp only [Gap.pull,reroute,maskFee,b,c,ite_false]
    exact h _ _ v

theorem renewed (u : Supports A w L J S l τ y γ (maskFee τ q') P₂ A₂ (mute τ M))
    (h : Bounded δ' q' M) (v : Located δ' γ)
    (x : Covers δ' L S y.2.1.2.2) : Local L S (convert y).1 := by
  obtain ⟨φ,V,g⟩ := u.full
  have t := g.reading (v:=y.2.1) u.marks u.uniform
  have s : Window.axes (convert y).1 = m := u.size
  rw [local_rewrite s]
  refine ⟨δ'.pull (reroute τ),⟨?_,?_⟩,?_⟩
  · intro i j e
    erw [t.1] at e
    by_cases z : i ∈ realm τ
    · have k : j ∈ realm τ := (g.here _).mpr (e ▸ (g.here _).mp z)
      change δ'.val (reroute τ i) (reroute τ j) = 0
      rw [reroute,reroute,ite_eq_right (real_active τ z),ite_eq_right (real_active τ k)]
      exact v _ _ (g.together _ z _ k e)
    obtain ⟨a,b⟩ := g.gate_outside z
    have h₁ := reroute_gate ((g.gate_eq a i).mp b)
    have h₂ := reroute_gate ((g.gate_eq a j).mp (e.symm.trans b))
    change δ'.val (reroute τ i) (reroute τ j) = 0
    rw [h₁,h₂,δ'.self]
  · intro i j e
    erw [t.2] at e
    change _ ≤ evalAt m y.1.fees i + evalAt m y.1.fees j
    rw [g.price]
    exact h.clean τ i j e
  intro i b j c a d h₀ h₁
  have e₀ : (layout τ).unit ⟨i,b⟩ = a := Fin.ext ((u.listed.one _).symm.trans h₀)
  have e₁ : (layout τ).unit ⟨j,c⟩ = d := Fin.ext ((u.listed.one _).symm.trans h₁)
  change _ ≤ δ'.val (reroute τ a) (reroute τ d)
  rw [← e₀,← e₁,reroute_unit,reroute_unit]
  exact x _ b _ c _ _ (u.listed.one ⟨i,b⟩) (u.listed.one ⟨j,c⟩)

end Tuning
end NR15.Root.High

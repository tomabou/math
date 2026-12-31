import Rank2.Walk.Owner

/-! Preservation of the numerical owner array under all three
changes to the roster. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

namespace Round
open Code Internal
variable {z : Fin d → K} {D₂ : Forest.EntryTable m 2 K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y : Lens.Banks m K}
  {E E' : Finset (Line m)} {f f' : Jobs m}

variable {a₀ : Gear d m k} {ρ : Rates} {C₀ : Cover m} 

variable {t t' : Trail m} {G G' : Area m}

variable {u₁ u₂ : Roster m}

variable [DecidableEq K] {owner : Fin m → ℕ} {W : Wire} {x₀ : W K}


theorem Exact.keep (he : Exact u₁ owner) (i : Fin m)
    (hp : ∀ j ∈ u₁.held, Disjoint t.area (u₁.area j)) (hi : i ∉ u₁.held) :
    Exact (u₁.keep i t) (set t.area (i.val+1) owner) := by
  constructor
  · intro j hj r hr
    by_cases h : j = i
    · subst j
      have h₀ : r ∈ t.area := by simpa [Roster.keep,Roster.area] using hr
      simp [set,h₀]
    have h₁ : j ∈ u₁.held := (mem_insert.mp hj).resolve_left h
    have h₂ : r ∈ u₁.area j := by simpa [Roster.keep,Roster.area,h] using hr
    have h₃ := disjoint_left.mp (hp j h₁).symm h₂
    rw [set,ite_eq_right h₃];exact he.at_site _ h₁ _ h₂
  intro r hr
  by_cases hh : r ∈ t.area
  · exact ⟨i,mem_insert_self ..,by simpa [Roster.keep,Roster.area] using hh⟩
  rw [set,ite_eq_right hh] at hr
  obtain ⟨j,hj,hj'⟩ := he.some _ hr
  have hne : j ≠ i := fun h => hi (h ▸ hj)
  exact ⟨j,mem_insert_of_mem hj,by simpa [Roster.keep,Roster.area,hne] using hj'⟩

theorem Exact.solo (he : Exact u₁ owner) (hi : i ∉ u₁.held) (hf : f.used = {i}) :
    Exact (u₁.pay f) owner := by
  refine ⟨fun j hj => he.at_site _ (mem_sdiff.mp hj).1,?_⟩
  intro r hr
  obtain ⟨j,hj,h⟩ := he.some _ hr
  exact ⟨j,mem_sdiff.mpr ⟨hj,by rw [hf,mem_singleton];exact fun h => hi (h ▸ hj)⟩,h⟩

theorem Exact.paired (he : Exact u₁ owner) (hi : i ∉ u₁.held) (hj : j ∈ u₁.held)
    (hf : f.used = {i,j}) :
    Exact (u₁.pay f) (set (u₁.area j) 0 owner) := by
  constructor
  · intro r hr u hu
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
    have hne : r ≠ j := by rw [hf,mem_insert,mem_singleton] at hn;tauto
    have ht := he.at_site _ hr _ hu
    have ho : u ∉ u₁.area j := by
      intro hh
      have hl := he.at_site _ hj _ hh
      exact hne (Fin.ext (Nat.succ.inj (ht.symm.trans hl)))
    rw [set,ite_eq_right ho];exact ht
  intro r hr
  unfold set at hr
  split at hr
  · omega
  next hn =>
    obtain ⟨u,hu,h⟩ := he.some _ hr
    refine ⟨u,mem_sdiff.mpr ⟨hu,?_⟩,h⟩
    rw [hf,mem_insert,mem_singleton]
    exact fun he => he.elim (fun he => hi (he ▸ hu)) (fun he => hn (he ▸ h))

end Round
end Rank2.Local


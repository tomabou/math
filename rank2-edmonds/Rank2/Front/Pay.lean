import Rank2.Front.Roster

/-! Appending jobs consumes only their own sources and weakens
crossing conditions on the remaining groups. -/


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


theorem Sound.pay (hs : Sound k B D₂ l G u₁)
    (hf : f.Valid k B D₂ l)
    (hd : Disjoint u₁.tasks.used f.used)
    (he : Disjoint u₁.tasks.skip f.skip)
    (hu : G ∪ f.used = insert i G) :
    Sound k B D₂ l (insert i G) (u₁.pay f) := by
  refine ⟨hs.tasks.add hf hd he,?_,?_,?_,?_,?_⟩
  · rw [←hu,←hs.parts]
    ext x
    simp only [Roster.pay,Jobs.add,mem_union,mem_sdiff];tauto
  · apply disjoint_left.mpr
    intro x hx hz
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    exact (mem_union.mp hz).elim (disjoint_left.mp hs.apart h₁) h₂
  · intro j hj r hr hne
    exact hs.disjoint (mem_sdiff.mp hj).1 (mem_sdiff.mp hr).1 hne
  · intro j hj
    exact hs.seen _ (mem_sdiff.mp hj).1
  intro j hj h
  exact (hs.clear _ (mem_sdiff.mp hj).1 h).mono subset_union_left

theorem Sound.solo (hs : Sound k B D₂ l G u₁) (hi : i ∉ G)
    (hf : Solo k B D₂ l i u₁.tasks.skip f) :
    Sound k B D₂ l (insert i G) (u₁.pay f) := by
  apply hs.pay hf.valid _ hf.fresh
  · rw [hf.used];ext j; simp [or_comm]
  rw [hf.used]
  exact disjoint_singleton_right.mpr fun h => hi (hs.used h)

theorem Sound.paired (hs : Sound k B D₂ l G u₁) (hi : i ∉ G) (hj : j ∈ u₁.held)
    (hf : Linked k B D₂ l i j f) :
    Sound k B D₂ l (insert i G) (u₁.pay f) := by
  apply hs.pay hf.1
  · rw [hf.2.1]
    exact disjoint_insert_right.mpr ⟨fun h => hi (hs.used h),
      disjoint_singleton_right.mpr (disjoint_left.mp hs.apart hj)⟩
  · rw [hf.2.2.1];simp
  rw [hf.2.1,union_insert,union_singleton,insert_eq_of_mem (hs.sub hj)]

end Round
end Rank2.Local


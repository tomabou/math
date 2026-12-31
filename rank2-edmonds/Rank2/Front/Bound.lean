import Rank2.Front.Pay

/-! The long groups fit disjointly into m sites. The short ones
already provide all the hypotheses of the response bound. -/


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


def Roster.short (u : Roster m) (k : ℕ) := u.held.filter fun i => (u.area i).card < k^2

theorem Sound.area_sum (hs : Sound k B D₂ l G u₁) :
    ∑ i ∈ u₁.held, (u₁.area i).card ≤ m := by
  rw [←card_biUnion hs.disjoint]
  simpa using (u₁.held.biUnion u₁.area).card_le_univ

theorem Sound.short_bound (hs : Sound k B D₂ l G u₁) (hk : 0 < k) :
    (G \ u₁.short k).card ≤ m / k^2 + u₁.tasks.used.card := by
  have he : G \ u₁.short k ⊆ (u₁.held \ u₁.short k) ∪ u₁.tasks.used := by
    rw [←hs.parts]
    intro i hi
    simp only [mem_sdiff,mem_union] at *
    tauto
  apply (card_le_card he).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_right
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    _ = ∑ _i ∈ u₁.held \ u₁.short k, k^2 := by simp
    _ ≤ ∑ i ∈ u₁.held \ u₁.short k, (u₁.area i).card := by
      apply sum_le_sum
      intro i hi
      have ⟨h₁,h₂⟩ := mem_sdiff.mp hi
      exact le_of_not_gt fun hn => h₂ (mem_filter.mpr ⟨h₁,hn⟩)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun _ _ _ => Nat.zero_le _)).trans hs.area_sum

theorem Sound.tight (hs : Sound k B D₂ l l.flat.toRoute.groups u₁) (hk : 0 < k) :
    Tight k B D₂ l u₁.tasks := by
  refine ⟨u₁.short k,hs.short_bound hk,?_⟩
  intro i hi
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  exact ⟨u₁.area i,hs.clear _ hi hc⟩

def Roster.weight (k : ℕ) (u : Roster m) := ∑ i ∈ u.held, (u.saved i).spent k
def ownership (u : Cover m) (G : Area m) := ∑ i ∈ G, (u.own i).card

theorem Sound.weight (hs : Sound k B D₂ l G u₁) : u₁.weight k ≤ m := by
  apply le_trans _ hs.area_sum
  exact sum_le_sum fun _ _ => min_le_right ..

theorem ownership_bound (hl : Clean g h B D l) (G : Area m) :
    ownership l.page G ≤ 2*m := by
  rw [ownership,←card_biUnion (Page.own_disjoint (u:=l.page) (s:=G) hl.split)]
  simpa [Line,mul_comm] using (G.biUnion l.page.own).card_le_univ

end Round
end Rank2.Local


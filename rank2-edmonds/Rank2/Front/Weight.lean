import Rank2.Front.Bound
/-! The part of the search charge that is still covered by retained
sets. Only a paired failure can release an earlier retained group. -/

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


theorem Roster.weight_keep (hi : i ∉ u₁.held) (k : ℕ) (t : Trail m) :
    (u₁.keep i t).weight k = t.spent k + u₁.weight k := by
  simp only [weight,keep,sum_insert hi,Function.update_self]
  apply congrArg (t.spent k + ·)
  exact sum_congr rfl (fun j hj => by rw [Function.update_of_ne
    (show j ≠ i from fun h => hi (h ▸ hj))])

theorem Roster.weight_solo (hi : i ∉ u₁.held) (hf : f.used = {i}) (k : ℕ) :
    (u₁.pay f).weight k = u₁.weight k := by
  have he : u₁.held \ f.used = u₁.held := by
    rw [hf]
    ext x
    simp only [mem_sdiff,mem_singleton]
    exact and_iff_left_of_imp fun hx h => hi (h ▸ hx)
  simp only [weight,pay,he]

theorem Roster.weight_paired (hi : i ∉ u₁.held) (hj : j ∈ u₁.held) (hf : f.used = {i,j})
    (k : ℕ) : u₁.weight k ≤ (u₁.pay f).weight k + k^2 := by
  have he : u₁.held \ f.used = u₁.held.erase j := by
    rw [hf]
    ext x
    have hh : x ∈ u₁.held → x ≠ i := fun hx h => hi (h ▸ hx)
    simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase];tauto
  simp only [weight,pay,he]
  rw [←sum_erase_add u₁.held (fun i => (u₁.saved i).spent k) hj]
  exact Nat.add_le_add_left (min_le_left ..) _

theorem Roster.sum_pay (hf : f.requests.length = 1) (u : Roster m) :
    (u.pay f).tasks.requests.length = u.tasks.requests.length + 1 := by
  simp [pay,Jobs.add,hf,Nat.add_comm]

theorem ownership_insert (u : Cover m) (hi : i ∉ G) :
    ownership u (insert i G) = (u.own i).card + ownership u G := sum_insert hi

end Round
end Rank2.Local

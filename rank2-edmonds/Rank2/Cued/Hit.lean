import Rank2.Cued.Free

/-! Upon a collision neither trail is needed after charging the request. -/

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

open Forest
variable {L : Type} {w₀ w₁ : ℝ}


def hit (a : Gear d m k) (u : Cover m) (s : Roster m) (i : Fin m) (t : Trail m)
    (j r : Fin m) : Watch (Desk d m) (Roster m) :=
  (focus .fst (contact a u i j r t (s.saved j))).bind fun f =>
    takeFlow ((book s f).post fun _ => color d (s.area j) 0)

theorem hit_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (hu : Sound k B D₂ l G u₁) (hi : i ∉ G)
    (hy : Lens.pairOK g ρ.t B l u₁.tasks.skip Y) (he : Exact u₁ owner)
    (ht : Reached B l.flat k i t) (hd : Meet u₁ t.area (some (j,i₀)))
    (hw : w₀ ≤ bill k ρ l.page G u₁ + allowance m k ρ t + findW t.area (some (j,i₀)))
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (hit a₀ l.page u₁ i t j i₀) (desk z B D₂ l R Y owner)
      (fun u y w => Done g ρ k z B D₂ l R (insert i G) u y (w₀+w)) ρ.peak := by
  have hn : i ∉ u₁.held := fun hx => hi (hu.sub hx)
  obtain ⟨hj,hi₀,hj₀⟩ := hd
  have hn' : i ≠ j := fun e => hn (e ▸ hj)
  have hp : Meets ((.fst : Code (Desk d m) _).run (height g) (desk z B D₂ l R Y owner))
      (state z B D₂ l R Y) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  unfold hit
  apply (focus_ok hp (contact_ok hc hs ht.trace (hu.seen j hj) hn' hi₀ hj₀ R Y)).bind_same
  rintro f y c ⟨rfl,hf,hc'⟩
  have hb := book_ok (W:=Desk d m) g (desk z B D₂ l R Y owner) u₁ f hf.2.2.2
  have ha := hb.post (f:=fun _ => color d (u₁.area j) 0)
    (color_ok g (state z B D₂ l R Y) owner (u₁.area j) 0 ρ.peak)
  apply Pays.take (ha.weaken le_rfl (by omega))
  refine ⟨hu.paired hi hj hf,⟨Y,_,rfl,?_,he.paired hn hj hf.2.1⟩,?_⟩
  · simpa only [Roster.pay,Jobs.add,hf.2.2.1,union_empty] using hy
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,← add_assoc,← add_assoc]
  exact (add_le_add (add_le_add (add_le_add hw hc') le_rfl) le_rfl).trans (pair_bill hc hu hi hj hf t i₀)

end Round
end Rank2.Local

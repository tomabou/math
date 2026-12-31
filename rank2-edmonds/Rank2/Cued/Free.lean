import Rank2.Cued.Desk
import Rank2.Internal.BillPay

/-! No overlap. Either keep the whole trail, or issue one request
and maintain the other index. -/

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


def Done (g : Gauge K) (ρ : Rates) (k : ℕ) (z : Fin d → K) (B : Mid m K)
    (D : EntryTable m 2 K) (l : Log m K) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) (G : Area m)
    (u : Roster m) (y : Desk d m K) (w : ℝ) :=
  Sound k B D l G u ∧
    (∃ Y v, y = desk z B D l R Y v ∧ Lens.pairOK g ρ.t B l u.tasks.skip Y ∧ Exact u v) ∧
    w ≤ bill k ρ l.page G u

def free (a : Gear d m k) (u : Cover m) (s : Roster m) (i : Fin m) (t : Trail m) :
    Watch (Desk d m) (Roster m) :=
  (firstSide (decideTrail a u i t.area s.tasks.skip) (Owners m)).bind fun r =>
    match r with
    | none => Flow.send (s.keep i t) (color d t.area (i.val+1))
    | some f => takeFlow (book s f)

theorem free_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (hu : Sound k B D₂ l G u₁) (hi : i ∉ G)
    (hy : Lens.pairOK g ρ.t B l u₁.tasks.skip Y) (he : Exact u₁ owner)
    (ht : Reached B l.flat k i t) (hd : Meet u₁ t.area none)
    (hw : w₀ ≤ bill k ρ l.page G u₁ + allowance m k ρ t + findW t.area none)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (free a₀ l.page u₁ i t) (desk z B D₂ l R Y owner)
      (fun u y w => Done g ρ k z B D₂ l R (insert i G) u y (w₀+w)) ρ.peak := by
  have hn : i ∉ u₁.held := fun hx => hi (hu.sub hx)
  unfold free
  apply (firstSide_ok (decide_ok hc hs hy R ht) (Q:=Owners m) owner).bind_same
  rintro (_|f) ⟨p,v⟩ c ⟨hv,ha⟩ <;> dsimp only [Decided] at hv ha <;> subst v
  · obtain ⟨rfl,ha,hc'⟩ := ha
    apply Pays.send (V:=fun _ : Roster m => Desk d m)
      (i:=u₁.keep i t) (color_ok g (state z B D₂ l R Y) owner t.area (i.val+1) ρ.peak)
    refine ⟨hu.keep hi ht.trace hd ha,⟨Y,_,rfl,hy,he.keep i hd hn⟩,?_⟩
    rw [← add_assoc]
    exact (add_le_add (add_le_add hw hc') le_rfl).trans (keep_bill hu hi ρ t)
  obtain ⟨hf,⟨Y',rfl,hy'⟩,hc'⟩ := ha
  apply Pays.take ((book_ok (W:=Desk d m) g (desk z B D₂ l R Y' owner) u₁ f hf.count).weaken
    le_rfl (Nat.zero_le ρ.peak))
  refine ⟨hu.solo hi hf,⟨Y',owner,rfl,hy',he.solo hn hf.used⟩,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,←add_assoc]
  exact (add_le_add (add_le_add hw hc') le_rfl).trans (solo_bill hc hu hi hf t)

end Round
end Rank2.Local

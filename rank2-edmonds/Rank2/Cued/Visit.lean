import Rank2.Cued.Hit
/-! One starting group. The initial price is part of the postcondition
so that the arms of a test may have different charges. -/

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


def visitFrom (a : Gear d m k) (u : Cover m) (s : Roster m) (i : Fin m) (P : Area m) :
    Watch (Desk d m) (Roster m) :=
  (firstSide (pursue a u.route i (k^2) ⟨P,fun _ => ⟨∅,0,0⟩⟩) (Owners m)).bind fun t =>
    (search d t.area).bind fun q =>
      match q with
      | none => free a u s i t
      | some (j,r) => hit a u s i t j r

def visit (a : Gear d m k) (u : Cover m) (s : Roster m) (i : Fin m) :=
  visitFrom a u s i (u.route.zone i)

theorem visit_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    {p : Desk d m K} (hu : Done g ρ k z B D₂ l R G u₁ p w₀) (hi : i ∉ G) :
    Pays g (visit a₀ l.page u₁ i) p
      (fun u y w => Done g ρ k z B D₂ l R (insert i G) u y (w₀+w)) ρ.peak := by
  obtain ⟨hu,⟨Y,v,rfl,hy,he⟩,hw⟩ := hu
  unfold visit visitFrom
  apply (firstSide_ok (expand_ok hc hs i hy R) (Q:=Owners m) v).bind_same
  rintro t ⟨p,v'⟩ c ⟨hv,hp,ht,hc'⟩
  dsimp only at hv hp
  subst p v'
  apply (search_ok g ρ.peak (state z B D₂ l R Y) he t.area).bind_same
  rintro (_|⟨j,r⟩) y c' ⟨rfl,hd,hc''⟩
  · apply (free_ok hc hs hu hi hy he ht hd (add_le_add (add_le_add hw hc') hc'') R).change
    intro s x w hh
    simpa only [add_assoc] using hh
  apply (hit_ok hc hs hu hi hy he ht hd (add_le_add (add_le_add hw hc') hc'') R).change
  intro s x w hh
  simpa only [add_assoc] using hh

def walkFrom (a : Gear d m k) (u : Cover m) (P : Fin m → Area m) :
    List (Fin m) → Watch (Desk d m) (Roster m)
  | [] => Flow.label (Roster.empty m)
  | i :: l => (walkFrom a u P l).bind fun s => visitFrom a u s i (P i)

def walk (a : Gear d m k) (u : Cover m) := walkFrom a u u.route.zone

theorem walk_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (hy : Lens.pairOK g ρ.t B l ∅ Y) (R : Fin (2*m) → Fin (2*m) → Fin (2*m))
    {L : List (Fin m)} (hn : L.Nodup) :
    Pays g (walk a₀ l.page L) (desk z B D₂ l R Y (fun _ => 0))
      (Done g ρ k z B D₂ l R L.toFinset) ρ.peak := by
  induction L with
  | nil =>
    rw [walk,walkFrom,List.toFinset_nil]
    apply Pays.label
    exact ⟨empty_ok k B D₂ l,⟨Y,_,rfl,hy,exact_empty m⟩,by rw [bill_empty]⟩
  | cons i L ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [walk,walkFrom,List.toFinset_cons]
    apply (ih hn).bind_same
    exact fun s p w hu => visit_ok hc hs hu (by simpa using hi)

end Round
end Rank2.Local

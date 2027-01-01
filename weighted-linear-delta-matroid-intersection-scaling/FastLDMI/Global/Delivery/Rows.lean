import FastLDMI.Global.Delivery.Send

/-! # Rows that stay in place through a block -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}
variable [DecidableEq K] {g : Tag} {H : List Tag} {Z : Matrix V W K}
    (cfg : Config T K v w M m β γ R S) (ok : Suitable M R γ S l)
    (target : Common l C) (pivot : t ∈ l) (cols : n = C.card) (nz : 0 < n)
    (small : n ≤ a)

def scope (l : Pack V K) := (shifts l).toFinset

def zone (l : Pack V K) (C : Finset V) := C ∪ scope l

def rest (l : Pack V K) (C : Finset V) (s : Stage V K) := (C \ scope l) ∩ s.active

theorem mem_scope : i ∈ scope l ↔ i ∈ shifts l := List.mem_toFinset

theorem scope_add (l r₀ : Pack V K) : scope (l++r₀) = scope l ∪ scope r₀ := by
  simp [scope,shifts]

theorem scope_len (l : Pack V K) : (scope l).card ≤ mass l := by
  refine (List.toFinset_card_le ..).trans ?_
  induction l with
  | nil => exact le_rfl
  | cons s l ih =>
    change (s.keys ++ shifts l).length ≤ s.width + mass l
    rw [List.length_append]
    exact Nat.add_le_add (by unfold Stage.width; omega) ih

theorem mass_len (l : Pack V K) : l.length ≤ mass l := by
  induction l with
  | nil => exact le_rfl
  | cons s l ih =>
    rw [List.length_cons,add_comm]
    exact Nat.add_le_add (show 1 ≤ s.width by unfold Stage.width; omega) ih

theorem together (ord : l.IsChain Adjacent) (start : t ∈ l) :
    Common l (rest l C t) := by
  intro i p
  obtain ⟨c,e⟩ := mem_inter.mp p
  exact aligned ord (fun u => (mem_sdiff.mp c).2 (mem_scope.mpr u)) start e

theorem recut (c : i ∈ C) (d : i ∈ D) (P : List (Shot V W K)) :
    effects (P.map (term C)) u i = effects (P.map (term D)) u i := by
  induction P with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,effects,List.sum_cons,add_apply,term,piece,of_apply,
      strip,if_pos c,if_pos d] at ih ⊢
    rw [ih]

theorem ordinary (z : uniform l i) (c : i ∈ C) (A : Matrix V W K) :
    result l A i u = A i u + effects ((generated l A).map (term C)) u i := by
  induction l generalizing A with
  | nil => simp [result,generated,effects]
  | cons s l ih =>
    obtain ⟨a,h⟩ := z s List.mem_cons_self
    rw [result,generated,ih (fun _ p => z _ (List.mem_cons_of_mem _ p)),List.map_append,extra,
      add_apply,← add_assoc,recut c a (s.emit A)]
    simp only [Stage.image,of_apply,if_pos a,if_neg h]

theorem absent (z : avoids l i) (c : ∀ s ∈ l, i ∉ s.active) (A : Matrix V W K) :
    result l A i u = A i u := by
  induction l generalizing A with
  | nil => rfl
  | cons s l ih =>
    have r := avoids_at z List.mem_cons_self
    rw [result,ih (fun p => z (List.mem_append_right s.keys p))
      (fun _ p => c _ (List.mem_cons_of_mem _ p))]
    simp only [Stage.image,of_apply,if_neg r,if_neg (c _ List.mem_cons_self)]

end
end FastLDMI.Global.Delivery

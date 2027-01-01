import FastLDMI.Global.Delivery.Agenda

/-! # One charged pass over both kinds of dyadic intervals -/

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

def pour (T : MM.Seed) (v : Axis V) (w : Axis W) (M m n : ℕ)
    (C : Finset V) (t : Stage V K) (P : List (Shot V W K)) (H : List Tag)
    (Z : Matrix V W K) :=
  roll H ref Z (bucket T v w M m n C t P)

def duration (β γ R M a m n : ℕ) (l : Pack V K) (H : List Tag) :=
  3 + (H.map fun g => 7 + rowTime β γ R M g.1 a m n l).sum

theorem rolled {Y X : Type} {a : X} {x : Y} {l : List X} {f : X → Y → Pulse Y}
    {p q t : Y → Prop} {b c : ℕ}
    (r : (roll l ref x f).Ensures p (3+b))
    (s : (f a (roll l ref x f).val).Ensures q c)
    (h : p (roll l ref x f).val → ∀ z, q z → t z) :
    (roll (a::l) ref x f).Ensures t (3+(7+c+b)) := by
  refine ⟨h r.1 _ s.1,?_⟩
  change 4+1+1+(roll l ref x f).time+1+(f a (roll l ref x f).val).time ≤ _
  have := r.2
  have := s.2
  omega

include cfg ok target pivot cols nz small in
theorem pour_ok (h : ∀ x ∈ H, x.1 ∈ S) (A Z : Matrix V W K) :
    (pour T v w M m n C t (generated l A) H Z).Ensures
      (Parcel.Total C ((batch H (generated l A)).map (term C)) Z)
      (duration β γ R M a m n l H) := by
  induction H with
  | nil => exact ⟨fun i j => by change Z i j = _; simp [batch],le_rfl⟩
  | cons g H ih =>
    let u := pour T v w M m n C t (generated l A) H Z
    have r := ih (fun _ p => h _ (List.mem_cons_of_mem _ p))
    have y := bucket_ok cfg ok target pivot cols nz small (h _ List.mem_cons_self) A u.val
    simp only [duration,List.map_cons,List.sum_cons] at r ⊢
    rw [batch,List.flatMap_cons,List.map_append]
    exact rolled r y (fun r _ v => combine r v)

end
end FastLDMI.Global.Delivery

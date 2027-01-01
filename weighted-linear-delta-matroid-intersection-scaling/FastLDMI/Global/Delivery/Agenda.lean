import FastLDMI.Global.Delivery.One

/-! # Addressing every bucket exactly once -/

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

def batch (H : List Tag) (P : List (Shot V W K)) :=
  H.flatMap (clip P)

theorem separated (h : H.Nodup) (c : ∀ z ∈ P, key z.1 ∈ H) :
    (batch H P).Perm P := by
  classical
  refine List.perm_iff_count.mpr ?_
  intro z
  have d (H : List Tag) (h : H.Nodup) :
      (batch H P).count z = if key z.1 ∈ H then P.count z else 0 := by
    induction H with
    | nil => simp [batch]
    | cons g H ih =>
      obtain ⟨n,r⟩ := List.nodup_cons.mp h
      change (clip P g ++ batch H P).count z = _
      rw [List.count_append,ih r,clip]
      by_cases k : key z.1 = g
      · rw [List.count_filter (by simpa using k)]
        simp [k,n]
      rw [List.count_eq_zero.mpr (by simp [k])]
      simp [k]
  rw [d H h]
  split
  · rfl
  rename_i m
  exact (List.count_eq_zero.mpr (fun a => m (c z a))).symm

theorem all_effect (h : H.Nodup) (c : ∀ z ∈ P, key z.1 ∈ H) :
    effects ((batch H P).map (term C)) = effects (P.map (term C)) :=
  ((((separated h c).map (term C)).map Shear.piece)).sum_eq

theorem extra (l r : List (Shear.Term V W K)) :
    effects (l++r) = effects l + effects r := by
  simp [effects]

theorem combine {l r : List (Shear.Term V W K)}
    (a : Parcel.Total C r A B) (b : Parcel.Total C l B E) :
    Parcel.Total C (l++r) A E := by
  intro i j
  rw [b,a,extra,add_apply]
  split <;> abel

end
end FastLDMI.Global.Delivery

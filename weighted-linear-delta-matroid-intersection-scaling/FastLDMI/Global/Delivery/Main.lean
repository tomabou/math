import FastLDMI.Global.Delivery.Drive

/-! # Batched application on a sparse domain -/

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
variable {Y : Finset V} {X : Matrix V W K}
variable {f : Action V W K} (menu : Menu S H)

def applyBlock (T : MM.Seed) (v : Axis V) (w : Axis W) (M m d : ℕ) (H : List Tag)
    (l : Pack V K) (Y : Finset V) (X : Matrix V W K) := do
  let z ← drive T v w M m H (d+1) l Y X
  Pulse.fst z

def Confined (l : Pack V K) (Y : Finset V) :=
  ∀ s ∈ l, s.active ⊆ Y

theorem partial_eq (q : Confined l Y) {z : Pass V W K} (a : Partial l Y X X z) :
    z.1 = result l X := by
  ext i j
  by_cases h : i ∈ zone l Y
  · exact a.1 _ h j
  have b : avoids l i := fun r => h (mem_union_right _ (mem_scope.mpr r))
  have c : ∀ s ∈ l, i ∉ s.active := fun s m p => h (mem_union_left _ (q s m p))
  exact (a.2.1 _ h j).trans (absent b c X).symm

include cfg menu ok in
theorem applyBlock_ok (h : l.length ≤ 2^d) (size : mass l ≤ a)
    (limit : Y.card ≤ a) (bound : Confined l Y) (X : Matrix V W K) :
    (applyBlock T v w M m d H l Y X).Ensures (· = result l X)
      (price β γ R S M a m Y.card d l+16) := by
  cases l with
  | nil =>
    change (X = X) ∧ (4+(2+4)+1+2 ≤ price _ _ _ _ _ _ _ _ _ _+16)
    exact ⟨rfl,by omega⟩
  | cons s l =>
    have r := drive_ok cfg menu d a (s::l) Y X X ok (by simp) h size limit
      (fun _ _ _ => rfl)
    apply Ensures.mono (n:=price β γ R S M a m Y.card d (s::l)+1+2)
    · unfold applyBlock
      apply Ensures.then_do r
      exact fun z t => ⟨partial_eq bound t,le_rfl⟩
    omega

end
end FastLDMI.Global.Delivery

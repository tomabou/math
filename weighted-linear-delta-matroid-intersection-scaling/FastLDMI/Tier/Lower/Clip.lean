import FastLDMI.Tier.Lower.Canonical

/-! # Ordinary clipped rows ignore empty directory entries -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Lower
open Polar Arbor Numeric Scaling Traverse Pulse Install Numeric.Dynamic Service Panel Tail
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {A A' : Mat (Axes T I) K} {f g : Snapshot T I K} {u : Store (Axes T I) K}
  {x x' : Memory T I K} {z : Zone}
  {m n M R D N L γ u₀ κ ρ a b : ℕ}
  {cfg : Solver T I K} {π : Pricer T I K} {loc : Site T I K}


section
variable [Fintype V] {C : V → Prop} {i : V} {h : Twig V K} {Y Z : Bin V K}

/-- Clipping bounds transport across an arbitrary empty directory. -/
theorem clip (p : Clipped m Y C i h) (e : EmptyOn Y All) (w : ∃ j, C j)
    (a : EmptyOn Z All) (b : n ≤ m ∨ Fintype.card V < m) :
    Clipped n Z C i h := by
  induction p with
  | point => exact .point
  | pair => exact .pair
  | @fork Y C i l f x c ordinary row kids ih =>
    refine .fork ?_ ?_ (fun j h => ih j h e ⟨j,h,rfl⟩)
    · obtain ⟨j,t⟩ := w
      exact fun z => absurd ((a j trivial).symm.trans (z j t)) (by simp)
    intro h
    apply row
    rcases b with b|b
    · exact lt_of_lt_of_le h b
    exact lt_of_le_of_lt (show Inventory.size C ≤ Fintype.card V from card_le_univ _) b
  | @held Y C i l f x c d pinned =>
    obtain ⟨j,t⟩ := w
    exact absurd ((e j trivial).symm.trans (pinned j t)) (by simp)

theorem transport {v : Store V K} (p : Normal m Y All v)
    (e : EmptyOn Y All) (a : EmptyOn Z All) (b : n ≤ m ∨ Fintype.card V < m) :
    Normal n Z All v :=
  fun j t => clip (p j t) e ⟨j,t,rfl⟩ a b

end

theorem exposed (p : Normal m f.bank All f.tree) (e : Clean f) :
    Normal m .empty All f.tree :=
  transport p e (fun _ _ => rfl) (.inl le_rfl)

theorem ordinary_memory (a : Actual A α y f) (e : Clean f) :
    ordinary y f.tree = {f with bank := .empty} := by
  have t := a.empty e
  have v := a.unspent e
  have w := a.origin e
  rcases f with ⟨⟨_,_,_⟩,_,_⟩
  simp only at t v w
  cases t; cases v; cases w; rfl

end
end FastLDMI.Tier.Lower

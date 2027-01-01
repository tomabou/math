import FastLDMI.Window.Tourney.Sweep

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Tourney
open MM (Result)
open Arms.Dag (steps)
variable {V : Type} [DecidableEq V]
  {A B C : Finset (V × V)} {q : V → ℤ} {i j k : V}
  {s t : List V} {r h : V × V} {a b n d : ℕ}
  {u l : ℤ} {z : Option (V × V)} {g : V → V → Result ℤ}
variable {x y : Heap V}

variable {s₀ t₀ : List V}

theorem remain (p : ∀ k ∈ t, q k ≤ q j) :
    rows q (fromHere q s j) t = rows q s t := by
  apply List.map_congr_left
  intro k e
  congr 1
  have w : ∀ i, 0 ≤ q i + q k → 0 ≤ q i + q j :=
    fun i h => h.trans (add_le_add_right (p k e) _)
  simp only [fromHere,List.filter_filter]
  congr 1
  funext i
  simp
  exact w i

theorem sweep_ok (p : Asc q s) (r₀ : Asc (-q) t) :
    (sweep q s t).value = rows q s t ∧
    (sweep q s t).cost ≤ 3+20*s.length+50*t.length := by
  induction t generalizing s with
  | nil =>
    simp [sweep,steps,rows]
  | cons j t ih =>
    obtain ⟨x,y⟩ := List.pairwise_cons.mp r₀
    have a : Asc q (fromHere q s j) := List.Pairwise.filter _ p
    have m : ∀ k ∈ t, q k ≤ q j := fun k w => by simpa using x k w
    obtain ⟨h,k⟩ := ih a y
    obtain ⟨u,v⟩ := suffix_ok p j
    rw [sweep]
    dsimp only
    rw [u,h,remain m]
    refine ⟨rfl,?_⟩
    dsimp only [steps,List.length_cons,List.length_nil]
    omega

def pile (q : V → ℤ) (s t : List V) :=
  (s.toFinset ×ˢ t.toFinset).filter fun r => 0 ≤ q r.1 + q r.2

theorem present : r ∈ pile q s t ↔ r.1 ∈ s ∧ r.2 ∈ t ∧ 0 ≤ q r.1 + q r.2 := by
  simp [pile,and_assoc]

theorem oneRow (q : V → ℤ) (s : List V) (j : V) :
    pile q s [j] = cells j (fromHere q s j) := by
  ext r
  simp [present,member,fromHere]
  grind

end Tourney

end
end FastLDMI.Gliding

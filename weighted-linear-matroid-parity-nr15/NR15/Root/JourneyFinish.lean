import NR15.Root.JourneyUnits

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [DecidableEq F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
  {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}
variable {u : I → ℕ} {A : Grid F} {z : Last.Answer} {m l n t : ℕ}
variable (s : Journey M rank o W U a l) (g : Slots.First rank o)
    (p₀ : Within (remaining M o a U) rank o a (W \ U) ∅)
    (w : Reading (remaining M o a U) χ (W \ U) u A)
    (v : Last.Correct A (sideOf χ (W \ U) u true) (sideOf χ (W \ U) u false) t z)
include s g p₀ w v

theorem Journey.finished (small : z.1.1 < t) (Z : Finset I)
    (h : Z ⊆ W \ took W U u z z.1.1) (e : Z.card = 2) (b) (x : Slots.Weak rank a b) :
    ¬Nonsingular (remaining M o a (took W U u z z.1.1)) (next o a b Z) := by
  intro r
  let B := chosenUnits (W \ U) u z z.1.1
  obtain ⟨q,c⟩ := w.selected v (m:=z.1.1) le_rfl
  have d : Disjoint U B := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (chosen_sub y)).2 x
  have f : Disjoint (U ∪ B) Z := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (h y)).2 x
  have z₀ : B ∪ Z ⊆ W \ U := by
    refine union_subset chosen_sub ?_
    intro i p
    obtain ⟨a₀,b₀⟩ := mem_sdiff.mp (h p)
    exact mem_sdiff.mpr ⟨a₀,fun s => b₀ (mem_union_left _ s)⟩
  have q₀ := (nested g .refl (s.regular g) (Z:=B) (by rwa [next_same]) d f x).mp r
  obtain rfl := p₀.nil x z₀ q₀
  rw [next_same] at q₀
  obtain ⟨m,y,i,j,x₀,x₁,u⟩ := w.block z₀ q₀
  rw [card_union_of_disjoint (disjoint_union_left.mp f).2,e] at y
  change B.card = _ at c
  exact v.full small m (by omega) i j x₀ x₁ u

end NR15.Root.Board

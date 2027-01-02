import NR15.Flag.HarborDraw
import NR15.Flag.RampSolve
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Foam
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Root.DNS Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x} {q : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {ξ : Mem ℕ}
    {D : Finset (Fin N)} {A : Ids} {d : Bool}
    {ι : Type} {T : ι → ℝ}

def pick (P : ℕ → Bool) (A : Ids) := Mix.unique (Stack.takeIf P A A.1)
theorem pick_len (P : ℕ → Bool) (A : Ids) : (pick P A).1 ≤ A.1 :=
  (Mix.unique_le _).trans (Stack.take_len ..)

theorem pick_names (v : Fold.Names A D) (P : ℕ → Bool) :
    Fold.Names (pick P A) (D.filter fun i => P i.val = true) := by
  have w : Tile.names (pick P A) = (D.filter (fun i => P i.val = true)).image Fin.val := by
    rw [pick,Mix.unique_names,Tile.names,Stack.contents]
    have y : (range A.1).image A.2 = D.image Fin.val := by
      ext j
      exact ⟨fun h => by obtain ⟨i,l,rfl⟩ := mem_image.mp h;exact v.get (mem_range.mp l),
        fun h => by obtain ⟨i,l,e⟩ := v.exists h;exact mem_image.mpr ⟨i,mem_range.mpr l,e⟩⟩
    rw [y]
    ext i
    simp [mem_image]
    grind
  refine ⟨w,?_⟩
  rw [← w]
  exact (Mix.unique_simple _).card.symm

def rows (r : ℕ) (A : Ids) : Mix.Shelf :=
  (A,pick (fun i => decide (i < r)) A)
theorem colour (v : Fold.Names A D) (w : ∀ i : Fin N, s i = 1 ↔ i.val < r) :
    Mix.coloured s D (rows r A) := by
  intro c
  cases c
  · rw [show D.filter (Beam.want s false) = D by ext i;simp [Beam.want]]
    exact v
  rw [show D.filter (Beam.want s true) =
      D.filter (fun i => decide (i.val < r) = true) by ext i;simp [Beam.want,w]]
  exact pick_names v (fun i => decide (i < r))

def seats (ξ : Mem ℕ) (r : ℕ) (A : Ids) := Mix.rekey ξ (rows r A)
theorem size (r : ℕ) (A : Ids) (d : Bool) (ξ : Mem ℕ) :
    (Mix.get (seats ξ r A) d).1 ≤ A.1 := by
  cases d
  · exact le_rfl
  exact pick_len _ _

variable (v : Fold.Names A D) (w : ∀ i : Fin N, s i = 1 ↔ i.val < r)
    (z : ∀ i : Fin N, ξ i.val = uid i) (inj : Function.Injective uid)
include v w z inj in
theorem listed (d : Bool) : Beam.Lists uid s d D (Mix.get (seats ξ r A) d) :=
  (colour v w).lists (fun i _ => z i) inj d

include v w in
theorem count (d : Bool) (ξ : Mem ℕ) :
    (Mix.get (seats ξ r A) d).1 = #(D.filter (Beam.want s d)) := by
  rw [seats,Mix.get_rekey]
  exact (colour v w d).card

end NR15.Flag.Aux.Foam

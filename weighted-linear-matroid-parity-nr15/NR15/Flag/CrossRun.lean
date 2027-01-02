import NR15.Flag.CrossPath
/-! Public numerical replay of an arbitrary block. The physical
sweep supplies the changing pivot coordinates to the flag sweep. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Crossing
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {d : Mem (Event F)} {S U : Set ℕ} {P Q R : Claim F}
    {G H M : Mem F}


open Sluice
abbrev Packet (F : Type) := Sluice.Job F × Bool × ℕ
def frame (x : Packet F) (t : ℕ) :=
  reel (((path x.1).2 t).1) x.2.1
def tape (x : Packet F) : Rotor.Reel F :=
  (depth x.1,tab (frame x 0) (depth x.1) (frame x))
def config (x : Packet F) : Rotor.Params := (cols x.1,cap x.1,x.2.2)
def flag (x : Packet F) : Rotor.Job F :=
  (tape x,config x,Sluice.back x.1,(runAll x.1).2)
def done (x : Packet F) := ((runAll x.1).1,Rotor.result (flag x))

variable {x : Packet F} {r : ℕ}
    (s : Sluice.Law x.1 n)
    {W : ℕ → Grid F} (a₀ : Walk x.1 W) (a₁ : Each x.1 W)
    (sound : Rotor.Sound (tape x) r)
    (size : Rotor.Sized (tape x) (config x) n r)
    (tags : Set.InjOn (label x.1) (range (depth x.1)))
    (map : ∀ i < depth x.1, (((path x.1).2 i).1) = d (o+i))
    {P₀ P₁ : ℕ → Claim F}
    (pass₀ : ∀ j ∈ Tile.names (cols x.1),
      Pass d o (depth x.1) x.2.1 x.2.2 (Sluice.back x.1) S (P₀ j) (P₁ j))

theorem frame_at (h : t < depth x.1) : (tape x).2 t = frame x t := tab_in _ _ h

include map in
theorem projected (h : t < depth x.1) :
    (flag x).1.2 t = reel (d (o+t)) x.2.1 := by
  change (tape x).2 t = _
  rw [frame_at h,frame,map _ h]

include s a₀ a₁ in
theorem physical (p : i ∈ Tile.names (rows x.1)) (q : j ∈ Tile.names (cols x.1))
    (probes : Set.InjOn (cols x.1).2 (range (cols x.1).1)) :
    (done x).1 j i = W (ending x.1) j i :=
  Sluice.target s a₀ a₁ probes p q

def Supply (x : Sluice.Job F) (W : ℕ → Grid F) (j : ℕ) (G : Mem F) :=
  (∀ t < depth x, G (label x t) = read (rows x) (W t j) (((path x).2 t).2.1)) ∧
  (∀ i, (∀ t < depth x, i ≠ label x t) → G i = old x j i)

include s a₀ a₁ sound size tags map pass₀
theorem flags (start : ∀ j ∈ Tile.names (cols x.1), ∀ G, Supply x.1 W j G →
      beginAt (Sluice.back x.1) (P₀ j) (P₁ j) G)
    (h : j ∈ Tile.names (cols x.1)) :
    beginAt (Sluice.back x.1) (P₁ j) (P₀ j) ((done x).2 j) ∧ hold S ((runAll x.1).2 j) ((done x).2 j) := by
  refine traverse (J:=flag x) (fun i h => projected map h) pass₀ (fun j t => start j t _ ?_) r sound size j h
  exact ⟨fun _ y => reading s a₀ a₁ size.probes tags y t,fun _ y => off y⟩

end NR15.Flag.Aux.Crossing


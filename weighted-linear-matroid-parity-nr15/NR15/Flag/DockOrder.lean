import NR15.Flag.TransferPack
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}

namespace Dock
open NR15.Root.DNS

abbrev Lane := ℕ × Ids
def height (x : Lane) := x.1
def width (x : Lane) := x.2.1
def label (x : Lane) := x.2.2
def order (s : Mix.Shelf) : Lane := ((Mix.unique s.2).1,Mix.together s.2 s.1)

theorem in_first {x : Mix.Bin} {A : Ids} (n : ℕ) :
    x.1.1 ≤ (Mix.scanIds x A n).1.1 ∧
    ∀ i < x.1.1, (Mix.scanIds x A n).1.2 i = x.1.2 i := by
  induction n with
  | zero => exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ n ih =>
    change _ ≤ (Mix.insertAt (Mix.scanIds x A n) (A.2 n)).1.1 ∧ ∀ i < x.1.1,
      (Mix.insertAt (Mix.scanIds x A n) (A.2 n)).1.2 i = _
    unfold Mix.insertAt
    split
    · exact ih
    refine ⟨ih.1.trans (Nat.le_succ _),fun i h => ?_⟩
    exact (store_other _ _ (h.trans_le ih.1).ne).trans (ih.2 i h)

variable {s₀ : Mix.Shelf}
theorem valid (s₀ : Mix.Shelf) : height (order s₀) ≤ width (order s₀) :=
  (in_first (x:=Mix.collect Mix.empty s₀.2) (A:=s₀.1) s₀.1.1).1

theorem covers (s₀ : Mix.Shelf) (i : ℕ) :
    (∃ j, j < width (order s₀) ∧ label (order s₀) j = i) ↔
      Mix.member s₀ true i ∨ Mix.member s₀ false i := by
  rw [show (∃ j, j < width (order s₀) ∧ label (order s₀) j = i) ↔
      i ∈ Tile.names (Mix.together s₀.2 s₀.1) from by
    simp [Tile.names,width,label,order],Mix.together_names,mem_union]
  rfl

theorem high (s₀ : Mix.Shelf) (i : ℕ) :
    (∃ j, j < height (order s₀) ∧ label (order s₀) j = i) ↔ Mix.member s₀ true i := by
  have y := (in_first (x:=Mix.collect Mix.empty s₀.2) (A:=s₀.1) s₀.1.1).2
  change _ ↔ i ∈ Tile.names s₀.2
  rw [← Mix.unique_names s₀.2]
  constructor
  · rintro ⟨j,h,rfl⟩
    exact mem_image.mpr ⟨j,mem_range.mpr h,(y j h).symm⟩
  intro h
  obtain ⟨j,b,rfl⟩ := mem_image.mp h
  exact ⟨j,mem_range.mp b,y j (mem_range.mp b)⟩

theorem injective (s₀ : Mix.Shelf) (i j : ℕ)
    (h : i < width (order s₀)) (k : j < width (order s₀))
    (l : label (order s₀) i = label (order s₀) j) : i = j :=
  Mix.together_simple (mem_range.mpr h) (mem_range.mpr k) l

theorem black (s₀ : Mix.Shelf) (h : i < width (order s₀)) :
    i < height (order s₀) ↔ Mix.member s₀ true (label (order s₀) i) := by
  refine ⟨fun v => (high _ _).mp ⟨_,v,rfl⟩,fun v => ?_⟩
  obtain ⟨j,m,e⟩ := (high _ _).mpr v
  exact (injective s₀ _ _ (m.trans_le (valid _)) h e) ▸ m

theorem limits (s₀ : Mix.Shelf) :
    height (order s₀) ≤ s₀.2.1 ∧ width (order s₀) ≤ s₀.2.1 + s₀.1.1 :=
  ⟨Mix.unique_le _,Mix.together_size⟩

theorem paid_order {I : Type} {s : I → Mix.Shelf} {T : I → ℝ} (b : Budget T)
    (h : ∀ i c, ((Mix.get (s i) c).1:ℝ) ≤ T i) : Paid F s (order ∘ s) T := by
  have a := Fixed.var.paid (F:=F) s b
  exact (a.snd.seq (Mix.unique_paid b (fun i => h i true))).fst.pair
    ((a.snd.pair a.fst).seq (Mix.together_paid b (fun i => h i true) (fun i => h i false)))
end Dock
end NR15.Flag.Aux.Vessel.Win

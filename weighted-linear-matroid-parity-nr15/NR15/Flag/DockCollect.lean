import NR15.Flag.DockPlace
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
abbrev Stage (F : Type) := Mix.Shelf × Chart × Aux.Table F × Flip.Board F
def value (s : Stage F) (i j : ℕ) :=
  let a := s.2.1.1
  let x := s.2.2.1
  if a i = 0 then
    if a j = 0 then Flip.cell s.2.2.2 (decode s.2.1 i) (decode s.2.1 j)
    else Aux.right x (decode s.2.1 i) (a j-1)
  else if a j = 0 then Aux.left x (a i-1) (decode s.2.1 j)
  else Aux.square x (a i-1) (a j-1)
def reflect (s : Stage F) (i j : ℕ) := 0 - value s j i
def collect (s : Stage F) := Mix.paint s.1 s.1 (value s) (reflect s) (fun _ _ => 0)

namespace Inserted
open Matrix
variable {z : ℕ → Fin N → F} {A : Mem ℕ} {ρ : Aux.Table F} {B : Flip.Board F}
    {u' v' : Fin N → F}
    (h : Inserted d₀ A ρ z)
    (b : ∀ i j : Fin N, Flip.cell B i.val j.val = e.A i j)
include h b

theorem left {l : Mix.Shelf} (a : d₀.lot 0 true i u') (p : d₀.lot 0 false j v') :
    value (l,chart e A,ρ,B) i j = e.form u' v' := by
  unfold value
  dsimp only [chart]
  change _ = u' ⬝ᵥ e.A *ᵥ v'
  by_cases r : A i = 0
  · rw [ite_eq_left r]
    obtain ⟨k,g,ink,rfl⟩ := h.base a r
    have s := ink rfl
    by_cases w : A j = 0
    · obtain ⟨l,t,_,rfl⟩ := h.base p w
      rw [ite_eq_left w,show decode (A,e.K,locator e.code N) i = k.val from g,
        show decode (A,e.K,locator e.code N) j = l.val from t,b,axis_dot]
      exact (dot_axis _ _).symm
    obtain ⟨l,_,rfl⟩ := h.ready _ _ _ p w
    rw [ite_eq_right w,show decode (A,e.K,locator e.code N) i = k.val from g,axis_dot]
    exact h.stored.right _ s _ l
  rw [ite_eq_right r]
  obtain ⟨_,ink,rfl⟩ := h.ready _ _ _ a r
  have s := ink rfl
  by_cases w : A j = 0
  · obtain ⟨l,t,_,rfl⟩ := h.base p w
    rw [ite_eq_left w,show decode (A,e.K,locator e.code N) j = l.val from t,
      dotProduct_mulVec,dot_axis]
    exact h.stored.left _ s _
  obtain ⟨l,_,rfl⟩ := h.ready _ _ _ p w
  rw [ite_eq_right w]
  exact h.stored.square _ s _ l

theorem full (m : d₀.describes 0 M) :
    d₀.valid 0 (collect (e.shelf M,chart e A,ρ,B)) := by
  have l := m.good.indexed
  refine Mix.written l.records l.records l.aligned l.aligned
    (fun i u a j v p => h.left b a p) ?_
  intro i u a j v p
  rw [reflect,h.left b p a,zero_sub]
  exact ((matrixForm e.alt).skew u v).symm
end Inserted

variable {I : Type} {T : I → ℝ}
def area (s : Mix.Shelf) := s.1.1 * s.2.1

theorem paid_collect {x : I → Stage F} (b : Budget T)
    (g : ∀ i, (area (x i).1:ℝ) ≤ T i) :
    Paid F x (collect ∘ x) T := by
  have l : Fixed F (fun x : Stage F => x.1.1) := by circuit
  have r : Fixed F (fun x : Stage F => x.1.2) := by circuit
  have a := Tile.paid (a:=x) r l
    (show Fixed F (fun x : (Stage F × ℕ) × ℕ => value x.1.1 x.1.2 x.2) by circuit)
    (show Fixed F (fun _ : Stage F => fun _ _ : ℕ => (0:F)) by circuit) b
    (fun i => by rw [Tile.cells,Nat.mul_comm];exact g i)
  exact ((Fixed.var.paid x b).pair a).seq
    (Tile.paid (Fixed.var.fst.seq l) (Fixed.var.fst.seq r)
      (show Fixed F (fun x : ((Stage F × Grid F) × ℕ) × ℕ => reflect x.1.1.1 x.1.2 x.2) by circuit)
      Fixed.var.snd b g)
end Dock
end NR15.Flag.Aux.Vessel.Win

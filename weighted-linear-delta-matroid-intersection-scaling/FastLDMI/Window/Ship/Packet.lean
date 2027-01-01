import FastLDMI.Window.Ship.Move

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ship
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry Recode Dock
variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {h : Axes T I → Bool}
  {β : MM.Bank} {ε γ : ℝ}
open scoped Classical

variable {U : Type} [Fintype U] [DecidableEq U] {w : W}
    {C : Finset (Axes T I)} {e : U → Axes T I} {g : Axes T I → U}
    {s : Finset U} {v : Axis U} {p : U} {Y₀ : Store U K} {H H₀ : Polar.Change U K}
    {A₀ : Matrix U U K} {κ m b r : ℕ} {j₀ : ℤ}
    {y₀ : Numeric.Face T I K} {α : I → ℤ} {f : Tier.Install.Snapshot T I K}
    {data : LDMI.Check.Data T I} {order : List W}
    {Q : Arbor.Input (Axes T I) K}

variable [DecidableEq K] {w₀ : Axis W} {v₀ : Axis (Axes T I)} {t₀ : Axis T} {i₀ : Axis I}
open Shelf

variable {w₁ : W} {d₀ : W → ℕ} {q : W → Option ℕ}
structure Packet (V K : Type) where
  area : Finset V
  box : Boxes.Box V
  answer : Epoch.Output (Fin box.n) K


def ask (w₀ : Axis W) (v₀ : Axis (Axes T I)) (β : MM.Bank)
    (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K)
    (t : Finset T) (w : W) (r : ℕ) : Result (Option (Packet (Axes T I) K)) :=
  let c := Boxes.sector w₀ v₀ B D w
  let b := Boxes.form v₀ c.val
  match b.value with
  | none => ⟨none,c.time+b.cost+steps [.read,.read,.jump,.write]⟩
  | some k =>
    let z := launch k.ax β B w k.out k.into x t (2*r)
    ⟨some ⟨c.val,k,z.value⟩,c.time+b.cost+z.cost+
      steps [
      .read,.read,.read,.jump,.mul,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .write,.write,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.write,.write]⟩

structure Permit (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W)
    (S : Chart T I K) (w : W) (x : Store (Axes T I) K)
    (X : Matrix (Axes T I) (Axes T I) K) (n r : ℕ)
    (γ ε : ℝ) (N : ℕ) (u : Packet (Axes T I) K) : Prop where
  area : u.area = reach B D w
  box : Boxes.Safe (reach B D w) u.box
  solved : Shelf.ResultOf B D S w x X n (2*r) u.box.out u.box.into
    (budget γ ε N u.box.ax.len) u.answer

theorem box_len {b : Boxes.Box (Axes T I)} (s : Boxes.Safe C b) :
    b.ax.len = C.card := (Boxes.length b.n).trans s.1

theorem room {b : Boxes.Box (Axes T I)} (s : Boxes.Safe C b)
    (m : v₀.len+1 ≤ N) : b.ax.len+1 ≤ N := by
  rw [v₀.length_eq] at m
  rw [box_len s]
  exact (Nat.succ_le_succ (card_le_univ C)).trans m

def tariff (γ ε : ℝ) (N k : ℕ) :=
  500*N + budget γ ε N k + 5100*(k+1)^2

theorem ask_ok (a : Flight.Fleet β ε γ) (p : w₀.len ≤ 2*N) (m : v₀.len+1 ≤ N)
    (q₀ : Start B D S x X n) (v : w ∈ B.verts) (t : (reach B D w).Nonempty)
    (y : (twice B).Legal (wait w (2*(r:ℤ)).toNat)) :
    let z := ask w₀ v₀ β B D x S.live w r
    ∃ u, z.value = some u ∧ Permit B D S w x X n r γ ε N u ∧
      z.cost+100 ≤ tariff γ ε N (Distance.size B D w) := by
  obtain ⟨k,c,d,f⟩ := Boxes.form_ok v₀ t
  have b := room d m
  obtain ⟨o,l⟩ := move (v:=k.ax) q₀ d.2 v a (by omega : k.ax.len ≤ N) y (by omega)
  have u := Boxes.sector_time w₀ v₀ B D w
  simp only [ask,Boxes.sector_val,c]
  refine ⟨_,rfl,⟨rfl,d,o⟩,?_⟩
  change (Boxes.sector w₀ v₀ B D w).time + (Boxes.form v₀ (reach B D w)).cost +
    (launch k.ax β B w k.out k.into x S.live (2*r)).cost + 64 + 100 ≤ _
  unfold tariff Distance.size
  have j : budget γ ε N k.ax.len = budget γ ε N (reach B D w).card := by rw [box_len d]
  have l₁ : (k.ax.len + 1)^2 = ((reach B D w).card + 1)^2 := by rw [box_len d]
  rw [j,l₁] at l
  omega

end Ship

end
end FastLDMI.Gliding

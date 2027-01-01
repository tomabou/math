import FastLDMI.Global.Delivery.Wrap
import FastLDMI.River.Cut

/-! # Balanced recursion over stages -/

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

abbrev Action (V W K : Type) :=
  Pack V K → Finset V → Matrix V W K → Pulse (Pass V W K)

def pair (f : Action V W K) (G : Finset V)
    (l r : Pack V K) (X : Matrix V W K) := do
  let p ← f l G X
  let B ← Pulse.fst p
  let P ← Pulse.snd p
  let q ← f r G B
  let E ← Pulse.fst q
  let Q ← Pulse.snd q
  let U ← River.chain P Q
  Pulse.join E U

def center (w : Axis W) (f : Action V W K) (G : Finset V)
    (l : Pack V K) (s : Stage V K) (tail : Pack V K) (X : Matrix V W K) :=
  inspect tail (fun _ => leaf w s X) (fun _ _ => do
    let z ← River.cut l l
    let p ← Pulse.fst z
    let q ← Pulse.snd z
    pair f G p q X)

def visit (T : MM.Seed) (v : Axis V) (w : Axis W) (M m : ℕ) (H : List Tag)
    (f : Action V W K) (l : Pack V K) (Y : Finset V) (X : Matrix V W K) :=
  inspect l (fun _ => Pulse.join X []) fun s tail => do
    let G ← screen v l
    let z ← center w f G l s tail X
    wrap T v w M m H s Y G z

/-- The supplied recursion depth bounds the height of the balanced binary
partition.  On valid inputs the zero-depth fallback is never executed. -/
def drive (T : MM.Seed) (v : Axis V) (w : Axis W) (M m : ℕ) (H : List Tag) :
    ℕ → Action V W K
  | 0 => fun _ _ X => do
    let _ ← ref false
    Pulse.join X []
  | d+1 => fun l Y X => do
    let _ ← ref true
    let n ← ref d
    visit T v w M m H (drive T v w M m H d) l Y X

def Handles (β γ M R m a : ℕ) (S : Finset ℕ) (d : ℕ) (f : Action V W K) :=
  ∀ (l : Pack V K) (Y : Finset V) (X A : Matrix V W K),
    Suitable M R γ S l → 0 < l.length → l.length ≤ 2^d →
    mass l ≤ a → Y.card ≤ a → Agrees (zone l Y) X A →
    (f l Y X).Ensures (Partial l Y X A) (price β γ R S M a m Y.card d l)

theorem first (h : Suitable M R γ S (l++r₀)) : Suitable M R γ S l :=
  ⟨h.ordered.left_of_append,fun s u => h.cheap s (List.mem_append_left _ u),
    Nat.le_trans (by simp) h.few⟩

theorem second (h : Suitable M R γ S (l++r₀)) : Suitable M R γ S r₀ :=
  ⟨h.ordered.right_of_append,fun s u => h.cheap s (List.mem_append_right _ u),
    Nat.le_trans (by simp) h.few⟩

end
end FastLDMI.Global.Delivery

import Rank2.Forest.ExposureTouch

/-! Comparison strategies on a chart. Static branch labels
are finite addresses from previous Boolean outcomes. A proof
of the rules by actual programs is given separately. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}


abbrev PairAt (m : ℕ) := Fin m × Fin m

structure Span (X : Set (Fin m)) where
  arcs : Finset (PairAt m)
  size : arcs.card ≤ 2*m
  symm : ∀ {i j}, (i,j) ∈ arcs → (j,i) ∈ arcs
  inside : ∀ {i j}, (i,j) ∈ arcs → i ∈ X
  linked : Star.Spread (fun i j => (i,j) ∈ arcs) X

abbrev Roads (m : ℕ) := Span (Set.univ : Set (Fin m))

def Span.Live (T : Span X) (W : Cells m K) := ∀ ⦃i j⦄, (i,j) ∈ T.arcs → Edge W i j

theorem Span.Live.spread {T : Span X} (h : T.Live W) : Star.Spread (Edge W) X :=
  T.linked.mono (fun _ _ _ _ e => h e)

inductive Tag (m : ℕ) where
  | edge (x y : Fin m)
  | large (x y : Fin m)
  | arc (x r u t : Fin m)
  deriving DecidableEq

def Tag.trueAt (W : Cells m K) : Tag m → Prop
  | .edge x y => Edge W x y
  | .large x y => defect W x y ≠ 0
  | .arc x r u t => Edge W x r ∧ ¬FitsCells W x r u t

abbrev Schedule (m : ℕ) := Finset (Tag m)

def Saved (S : Schedule m) (W Z : Cells m K) :=
  ∀ p ∈ S, Tag.trueAt W p → Tag.trueAt Z p

def part (W : Cells m K) (σ : Fin 6 → Fin m) : Cells 6 K :=
  fun i j => W (σ i) (σ j)

structure Shift (σ : Fin 6 → Fin m) (W Z : Cells m K) : Prop where
  grow : ∀ ⦃x u r t l⦄, Fork (part W σ) x u r →
    ¬FitsCells (part W σ) x r u t → FitsCells (part W σ) x r u l → Edge (part W σ) t l →
    Switch (part Z σ) x u t ∨ Fork (part Z σ) x t r ∨ Fork (part Z σ) u t r
  touch : ∀ ⦃x r u t k l⦄, Edge (part W σ) x r → Corner (part W σ) x r u t k l →
    Attached (part Z σ) x r u t ∧ ¬FitsCells (part Z σ) x r u t

abbrev Claim (m : ℕ) := ∀ (K : Type) [Field K], Cells m K → Prop
abbrev Game (m : ℕ) := ℕ → ℕ → Claim m → Prop

variable {P Q : Claim m}

def add (P Q : Claim m) : Claim m := fun K _ W => P K W ∧ Q K W

def flag (p : Tag m) (v : Bool) : Claim m :=
  fun _ _ W => v = true ↔ Tag.trueAt W p

def known (G : Roads m) : Claim m := fun _ _ W => G.Live W
def site (σ : Fin 6 → Fin m) : Claim m := fun _ _ W => Good (part W σ)
def dense (m : ℕ) : Claim m := fun _ _ W => Alternates W ∧ Crosses W

def LeadsTo (P Q : Claim m) := ∀ {K : Type} [Field K] {W : Cells m K}, P K W → Q K W

structure Rules (G : Roads m) (q : Game m) : Prop where
  weaken : ∀ {i b c P Q}, q i b Q → b ≤ c → LeadsTo P Q → q i c P
  known : ∀ {i b P}, q i b (add P (known G)) → q i b P
  ask : ∀ {i b P} (p : Tag m), (∀ v, q i b (add P (flag p v))) → q i (1+b) P
  check : ∀ {i b P} (σ : Fin 6 → Fin m), q i b (add P (site σ)) → q i (1+b) P
  all : ∀ {i b P}, q i b (add P (dense m)) → q i (m*m+b) P
  move : ∀ {i b P Q} (σ : Fin 6 → Fin m) (S : Schedule m),
    i < 2*m → S.card ≤ 16*m →
    (∀ {K : Type} [Field K] {W Z : Cells m K}, P K W → Saved S W Z → Shift σ W Z → Q K Z) →
    q (i+1) b Q → q i (m+b) P
  finish : ∀ {i b P} (x y r : Fin m),
    (∀ {K : Type} [Field K] {W : Cells m K}, P K W → (∃ k, Whole W k) ∨ Roots W x y r) →
    q i b P

end Rank2.Expose.Play


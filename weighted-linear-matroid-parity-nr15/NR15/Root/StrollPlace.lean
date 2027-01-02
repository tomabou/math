import NR15.Root.StrollPeek

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Stroll
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}

structure Place (I F : Type) where
  S : Finset I
  R : Finset ℕ
  V : Finset ℕ
  H : Finset ℕ
  e : ℕ → Role I F
  g : ℕ → ℕ
  c : Canvas F
  d : Diary F
  p : ℕ
  q : ℕ

variable {a b₀ a₁' a₂' : Place I F}
structure Good (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (U W : Finset I) (N : ℕ) (permit : ℕ → Finset I → Prop)
    (v : Desk F) (a : Place I F) : Prop where
  rack : Rack K h ρ ι χ a.S U W N permit v a.R a.V a.H a.e a.g a.c a.p a.q
  clear : Clear K W ι χ v.1.2 a.c a.d
  time : tick a.c + 2 * Decay.left h a.S a.V a.e < cap a.c

structure Motion (h : I → I) (χ : I → Bool) (m : ℕ)
    (a b : Place I F) (p q : ℕ) : Prop where
  stride : Stride m a.c a.d b.c b.d (2*p) q
  drops : Decay.Drops h χ a.S a.V a.e h b.S b.V b.e p q
  sub : b.S ⊆ a.S
  budget : b.p ≤ a.p + p
  ink : b.q ≤ a.q + q

theorem Motion.refl (h : I → I) (χ : I → Bool)
    (t : Gate.sources (panel a.c) ≤ mass a.c) : Motion h χ m a a 0 0 :=
  ⟨.refl t,.refl ..,Subset.refl _,le_rfl,le_rfl⟩

theorem Motion.trans (f : Motion h χ m a b₀ p₀ q₀) (z : Motion h χ m b₀ a₁' p₁ q₁) :
    Motion h χ m a a₁' (p₀+p₁) (q₀+q₁) :=
  ⟨by rw [Nat.mul_add];exact f.stride.trans z.stride,f.drops.trans z.drops,z.sub.trans f.sub,
    by have := f.budget;have := z.budget;omega,
    by have := f.ink;have := z.ink;omega⟩

theorem Motion.time (f : Motion h χ m a b₀ p₀ q₀)
    (t : tick a.c + 2 * Decay.left h a.S a.V a.e < cap a.c) :
    tick b₀.c + 2 * Decay.left h b₀.S b₀.V b₀.e < cap b₀.c := by
  rw [f.stride.flow.cap]
  have := f.stride.flow.steps
  have := f.drops.plain
  omega

end NR15.Root.Stroll

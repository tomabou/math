import Rank2.Internal.NoCenter
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
variable {V A : Type}
def Rectangle (E : V → V → Prop) (S T : Set V) := ∀ i ∈ S, ∀ j ∈ T, E i j → ∀ x ∈ S, ∀ y ∈ T, E x y ↔ E x j ∧ E i y
structure Prime (E : V → V → Prop) : Prop where
  symm : ∀ {i j}, E i j → E j i
  irref : ∀ i, ¬E i i
  large : 5 ≤ Nat.card V
  simple : ∀ S, Rectangle E S Sᶜ → S.Subsingleton ∨ Sᶜ.Subsingleton
structure Eqns [AddCommGroup A] (E : V → V → Prop) (f : V → V → A) (e : A) : Prop where
  edge : ∀ {i j}, E i j → f i j - f j i = e
  line : ∀ {i j k}, E j k → ¬E i j → ¬E i k → f i j = f i k
  angle : ∀ {i j k}, i ≠ j → ¬E i j → E i k → E j k → f k i - f k j + f j i - f i j = e
def Trivial [AddCommGroup A] (E : V → V → Prop) (f : V → V → A) := ∃ (u : V → A) (c : A), (∀ i j, i ≠ j → ¬E i j → f i j = u i) ∧ (∀ i j, E i j → f i j = u i + u j + c)
def Homogeneous : Prop := ∀ {V A : Type} [AddCommGroup A] {E : V → V → Prop} {f : V → V → A}, Prime E → Eqns E f 0 → Trivial E f
def Between (w : V × Bool → ℕ) (i : V) (p : V × Bool) := w (i,true) < w p ∧ w p < w (i,false)
structure Word (E : V → V → Prop) (w : V × Bool → ℕ) : Prop where
  inj : Function.Injective w
  order : ∀ i, w (i,true) < w (i,false)
  cross : ∀ i j, E i j ↔ ¬(Between w i (j,true) ↔ Between w i (j,false))
def Circle : Prop := ∀ {V : Type} {E : V → V → Prop} {f : V → V → ZMod 2}, Prime E → Eqns E f 1 → ∃ w, Word E w
end Rank2.Internal.Naji
namespace Rank2.Internal.Cut
open Polynomial
abbrev PrimeReply (m : ℕ) := Both Flag (Table (Fin 5) (AddrV m))
abbrev PrimeSolver (d m : ℕ) := Code (DenseRaw d m) (PrimeReply m)
variable {m d : ℕ} {K : Type} [Field K]
def PrimeAnswer (need : Bool) (a : Left m K) (C : Mid m K) (b : Right m K) (y : PrimeReply m K) := (y.1 = false ∧ Vanishes a C b (Support.all m) 0) ∨ (y.1 = true ∧ ¬Vanishes a C b (Support.all m) 0 ∧ (need = true → ¬Vanishes a C b (included (Set.range y.2)) 0))
def PrimeCorrect (need : Bool) (q : PrimeSolver d m) (w : ℕ) (P : ℕ[X]) := ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K) (hi : Admissible g h z a C b), Naji.Prime (system hi.pairwise hi.active).edge → NoCenter (Rect.normal a C b) → Yields g q (normalized z a C b) (PrimeAnswer need a C b) w (P.eval (h+d+m))
def PrimeSpeed (need : Bool) (s : ℝ) := ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m : ℕ, 5 ≤ m → c*width m ^ 2 ≤ d → ∃ (q : PrimeSolver d m) (w : ℕ), PrimeCorrect need q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s
end Rank2.Internal.Cut

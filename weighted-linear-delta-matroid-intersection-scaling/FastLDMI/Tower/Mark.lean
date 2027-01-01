import FastLDMI.Tower.Heat

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Tower
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
variable {X Y Z : List (Stash.Trace V)} {e : Stash.Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}
variable  {G : Finset V}
variable {I : Finset V}
variable {J : Finset V} {F : V → List (Stash.Trace V)} {ρ : List (Event V K)}


/-- The innermost group I stays on the path of every pending shear.
A suffix F i survives below these shears at every i in I. -/
structure Panel (M a : ℕ) (D C I : Finset V) (x : Store V K) (X : List (Stash.Trace V))
    (t : ℕ) : Prop where
  half : a < 2*I.card
  large : Suits M a X
  paid : ∃ F : V → List (Stash.Trace V),
    (∀ i ∈ I, (stack C x i).tail = X.tail ++ F i) ∧
    (∑ i ∈ I, coin M D C x i) + I.card*(share M a*silence D X) ≤
      (∑ i ∈ I, debt D M (F i)) + t

variable (b₀ : Panel M a D C I x X t)
include b₀

theorem Panel.enough (s : a ≤ M^3) (b : 0 < a) (p : ℤ) :
    M^3*(heat X p-6) ≤ 2*t := by
  obtain ⟨F,r,z⟩ := b₀.paid
  have f (i : V) (u : i ∈ I) :
      M^3*(heat X p-6) + a*debt D M (F i) ≤
        a*(coin M D C x i + share M a*silence D X) := by
    rw [coin,r i u]; exact fee s b b₀.large D (F i) p
  have e := sum_le_sum f
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at e
  have u := Nat.mul_le_mul_left a z
  rw [mul_add a (∑ i ∈ I, debt D M (F i))] at u
  have k : I.card*(M^3*(heat X p-6)) ≤ a*t := by omega
  apply Nat.le_of_mul_le_mul_left _ b
  refine (Nat.mul_le_mul_right _ b₀.half.le).trans ?_
  rw [mul_assoc,mul_left_comm a 2]
  exact Nat.mul_le_mul_left _ k

theorem Panel.across (q : ∀ i ∈ I, stack C x i = stack E y i) :
    Panel M a D E I y X t := by
  refine ⟨b₀.half,b₀.large,?_⟩
  obtain ⟨F,p,u⟩ := b₀.paid
  refine ⟨F,fun i r => by rw [← q i r]; exact p i r,?_⟩
  rw [sum_congr (s₂:=I) (g:=coin M D C x) rfl (fun i b => by rw [coin,coin,q i b])]
  exact u

theorem Panel.next (g : I ⊆ G) (w : Affords M a D C G x y v)
    (r : Suits M a Y) (d : silence D Y ≤ silence D X + mute D G)
    (u : ∀ i ∈ I, ∀ f, (stack C x i).tail = X.tail ++ f →
      (stack C y i).tail = Y.tail ++ f) :
    Panel M a D C I y Y (t+v) := by
  obtain ⟨F,k,h⟩ := b₀.paid
  refine ⟨b₀.half,r,F,fun i b => u i b _ (k i b),?_⟩
  have e := w I g
  have l := Nat.mul_le_mul_left I.card (Nat.mul_le_mul_left (share M a) d)
  rw [mul_add,mul_add] at l
  omega


end
end FastLDMI.Tower

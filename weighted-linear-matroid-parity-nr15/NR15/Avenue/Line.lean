import NR15.Avenue.Fate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Avenue

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}


def touched (a : Deck F n) (X : List (Fin n)) (i : Fin n) (d : ℕ) :=
  ∃ j ∈ X, j ∈ zone a d i

def selected (f : ℕ → ℕ) (a b : Deck F n) (L : List (Stroke F n)) (i : Fin n)
    (l r : ℕ) := (Ico l r).image (slot f a b L i)

def shift (f : ℕ → ℕ) (a b : Deck F n) (L : List (Stroke F n)) (i : Fin n)
    (l r : ℕ) (k : ℕ) :=
  let d := Function.invFunOn (slot f a b L i) (↑(Ico l r)) k
  depot b (dest a b L i d) i

structure Line (κ : Archive F (Fin n)) (a b : Deck F n) (L : List (Stroke F n))
    (χ : Fin n → Bool) (π ρ : Fin n → ℤ) (i : Fin n) (g : Fin n → ℕ) (f : ℕ → ℕ)
    (X : List (Fin n)) (l r : ℕ) : Prop extends Fate κ a b L χ π ρ i g f where
  live : ∀ d ∈ Ico l r, Fresh a b L i g d
  seen : ∀ d ∈ Ico l r, touched a X i d

namespace Line
variable (q : Line κ a b L χ π ρ i g f X l r)
include q

theorem inj : Set.InjOn (slot f a b L i) (↑(Ico l r)) := by
  intro d y t z k
  exact dest_inj (q.live d y).1 (q.live t z).1
    (unique q.row (q.carry (q.live _ y)).1 (q.carry (q.live _ z)).1 k)

theorem price (y : d ∈ Ico l r) :
    shift f a b L i l r (slot f a b L i d) = depot b (dest a b L i d) i := by
  unfold shift
  rw [q.inj.leftInvOn_invFunOn y]

theorem chain :
    Height.Chain κ X (selected f a b L i l r) (shift f a b L i l r) := by
  constructor
  · intro k v
    obtain ⟨d,y,rfl⟩ := mem_image.mp v
    exact (q.area (q.live d y)).1
  · intro k v
    obtain ⟨d,y,rfl⟩ := mem_image.mp v
    obtain ⟨j,u,w⟩ := q.seen _ y
    exact ⟨j,u,(q.same (q.live _ y) _).mpr w⟩
  refine ⟨slot f a b L i l,?_⟩
  intro k v m
  obtain ⟨d,y,rfl⟩ := mem_image.mp v
  have b₀ : d ≠ l := mt (congrArg (slot f a b L i)) m
  have u₀ := mem_Ico.mp y
  cases d with
  | zero => omega
  | succ d =>
    have z : d ∈ Ico l r := mem_Ico.mpr (by omega)
    have e := dest_succ (q.live d z).1
    have t := (q.carry (q.live _ y)).1
    rw [e] at t
    refine ⟨_,mem_image_of_mem _ z,?_,?_⟩
    · rw [slot,e];exact (linked q.row t).2
    rw [q.price z,q.price y,slot,e]
    exact offset q.row q.sums t

end Line


end NR15.Avenue

import FastLDMI.Balance.Crown

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Balance
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}

open Meter
variable {p₀ : V} {w₀ : Answer V K} {X : V → Twig V K} {Y₃ : V → Matrix V V K}


open Hunt.Code

def together (μ : V → V) (C : Finset V) :=
  ∑ i ∈ C, ∑ j ∈ C, if μ i = μ j then 1 else (0:ℕ)

theorem together_eq (μ : V → V) (C : Finset V) :
    pairs μ C + together μ C = C.card^2 := by
  unfold pairs together
  rw [← sum_add_distrib]
  have h (i) (t : i ∈ C) : (∑ j ∈ C, if μ i ≠ μ j then 1 else (0:ℕ)) +
      (∑ j ∈ C, if μ i = μ j then 1 else 0) = C.card := by
    rw [← sum_add_distrib]
    have v (j) (g : j ∈ C) : (if μ i ≠ μ j then 1 else (0:ℕ)) +
        (if μ i = μ j then 1 else 0) = 1 := by by_cases p : μ i = μ j <;>simp [p]
    simp only [sum_congr rfl v,sum_const,smul_eq_mul,mul_one]
  rw [sum_congr rfl h,sum_const,smul_eq_mul,sq]

theorem more_pairs (s : J ⊆ C) (a : Keep J C x y) :
    pairs y.m C + J.card^2 ≤ pairs x.m J + C.card^2 := by
  have w : together x.m J ≤ together y.m C := by
    refine le_trans ?_ (sum_le_sum_of_subset s (f:=fun i => ∑ j ∈ C,
      if y.m i = y.m j then 1 else (0:ℕ)))
    refine sum_le_sum fun i g => le_trans ?_ (sum_le_sum_of_subset s)
    exact (sum_congr rfl (fun j k => by rw [(a i g).1,(a j k).1])).le
  have := together_eq x.m J
  have := together_eq y.m C
  omega

theorem pairs_le (μ : V → V) (C : Finset V) : pairs μ C ≤ C.card^2 := by
  have := together_eq μ C; omega

theorem split_piece {Y₀' : Store V K} (p : Keep J C x y) (q : Keep J C x₀ Y₀') (s : J ⊆ C) (g : j ∈ J)
    (μ : V → V) :
    splitFee μ j C y Y₀' 0 = splitFee μ j J x x₀ 0 := by
  unfold splitFee
  have a (i) (b : i ∈ J) : Armed.dist μ x x₀ 0 i j = Armed.dist μ y Y₀' 0 i j := by
    rw [Armed.dist,Armed.dist,equal_at p b g,equal_at q b g]
  rw [sum_congr rfl a]
  symm
  refine sum_subset s ?_
  intro i d t
  have u {r z : Store V K} (k : Keep J C r z) : joint z i j = 0 := by
    apply if_neg
    intro e
    have m : i ∈ part C z.m (z.m j) := mem_part.mpr ⟨d,e⟩
    rw [← (k j g).2.2.2] at m
    exact t (smaller _ _ _ m)
  simp [Armed.dist,u p,u q]


end
end FastLDMI.Balance

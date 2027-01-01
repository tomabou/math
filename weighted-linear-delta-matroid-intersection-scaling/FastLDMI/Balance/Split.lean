import FastLDMI.Balance.Pairs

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


theorem split_raised (w : Branch P (inside C) h q L l f x.toBed B)
    (μ : V → V) (j : V) (x₀ y : Store V K) :
    splitFee μ j C (crown h q l f x) y 0 =
    splitFee μ j C x x₀ 0 + splitFee μ j C x₀ y l := by
  rw [← split_add,zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [Armed.dist,Armed.dist,crown_joint w i j]
  split <;> omega

theorem split_bound (w : Repaired e (inside C) P Q x y L N) (r : Raise P Q (inside C))
    (s : Span (inside C) e) (g : j ∈ C) (d : C.card ≤ a) {t : ℤ}
    (v : extra P Q C ≤ t) :
    |splitFee Q.mate j C x y 0| ≤ (a:ℤ)*t := by
  have m := r.nonneg s
  rw [increase_eq P Q s] at m
  have a₀ : 0 ≤ t := m.trans v
  calc
    _ ≤ ∑ i ∈ C, |Armed.dist Q.mate x y 0 i j| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ C, t := by
      refine sum_le_sum fun i h => ?_
      rw [Armed.dist,zero_add,r.same]
      split
      · rwa [abs_zero]
      rename_i p
      have l := w.depth r s h g (not_or.mp p).1 (not_or.mp p).2
      rw [increase_eq P Q s] at l
      exact l.trans v
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr d) a₀

theorem split_start (w : Children n P Q C x L S Y₂) (g : j ∈ C)
    (d : C.card ≤ a) {t : ℤ} (v : extra P Q C ≤ t) :
    |splitFee Q.mate j C x (Small.start C x S) 0| ≤ (a:ℤ)*t := by
  let s := Span.subtype (inside C)
  have z : Repaired _ _ P Q x (joined C x S) L (blockMap x.m Y₂) :=
    ⟨w.old,w.forest,w.price s⟩
  have k : Keep C C (joined C x S) (Small.start C x S) := by
    intro i p
    refine ⟨(piece_label w p).symm,rfl,(if_pos (w.domain p)).symm,?_⟩
    ext z
    by_cases a : z ∈ C
    · simp only [mem_part,piece_label w p,piece_label w a];rfl
    simp [a]
  have b : Keep C C x x := fun _ _ => ⟨rfl,rfl,rfl,rfl⟩
  rw [split_piece b k Subset.rfl g]
  exact split_bound z w.raise s g d v


end
end FastLDMI.Balance

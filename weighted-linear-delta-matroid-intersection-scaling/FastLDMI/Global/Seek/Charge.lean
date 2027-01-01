import FastLDMI.Global.Seek.Kind

/-! # The crossed side comparisons telescope down the tree -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}


def score (S : Script V W K) := (S.map mass).sum

theorem flat (s : List V) (p : s.Nodup) (g : V → Script V W K) :
    score (s.flatMap g) = ∑ i ∈ s.toFinset, score (g i) := by
  rw [List.sum_toFinset _ p]
  induction s with
  | nil => simp [score]
  | cons i s ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,ih (List.nodup_cons.mp p).2 |>.symm]
    simp [score]

theorem width (a : Prepared v γ d C h x φ l p) (n : Split C x.m) :
    C.card * (C.card-(part C x.m p.child).card) +
      (∑ i ∈ sons C x.m, (part C x.m i).card^2) ≤ C.card^2 := by
  let y := (part C x.m p.child).card
  have t : (∑ i ∈ sons C x.m, (part C x.m i).card^2) ≤ C.card*y := by
    calc
      _ ≤ ∑ i ∈ sons C x.m, (part C x.m i).card*y := sum_le_sum fun i z => by
        rw [pow_two];exact Nat.mul_le_mul_left _ (a.best.2 i z)
      _ = _ := by rw [← sum_mul,n.parts]
  exact (Nat.add_le_add_left t _).trans
    (by rw [← mul_add,Nat.sub_add_cancel (n.strict _).le,pow_two])

theorem outline_score (z : Outline v γ d u A S) : score S ≤ A.scope.card^2 := by
  induction z with
  | point | pair => simp [score,mass,Manual.leaf]
  | fork h w p f _ ih =>
    rw [score,List.map_cons,List.sum_cons]
    change _ + score _ ≤ _
    rw [flat _ f.1.1,f.1.2]
    simp only [mass,Manual.parent,p.amount,p.width]
    exact (Nat.add_le_add_left (sum_le_sum ih) _).trans (width p w)

theorem script_score (w : Whole v γ d C T S) (r : Forest Q (inside C) T M) :
    score S ≤ C.card^2 := by
  obtain ⟨l,z,t,y,rfl⟩ := w.layout
  rw [flat l t.1,t.2,pow_two]
  calc
    _ ≤ ∑ i ∈ sons C T.m, (part C T.m i).card*C.card := by
      refine sum_le_sum fun i g => (outline_score (y i g)).trans ?_
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (card_le_card (smaller ..))
    _ = _ := by rw [← sum_mul,partition r.toSurface]

end
end FastLDMI.Global.Seek

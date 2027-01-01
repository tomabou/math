import FastLDMI.Global.Seek.Amount

/-! # Unmarked opening count on the preorder script -/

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

open Path
variable {Z : Store V K} {g' : V} {i₀ : V}

def tally (f : Entry V W K → ℕ) (S : Script V W K) := (S.map f).sum

@[simp] theorem tally_cons (f : Entry V W K → ℕ) (b : Entry V W K) (S : Script V W K) :
    tally f (b::S) = f b + tally f S := by simp [tally]

@[simp] theorem tally_append (f : Entry V W K → ℕ) (s t : Script V W K) :
    tally f (s++t) = tally f s + tally f t := by simp [tally]

theorem tally_flat (f : Entry V W K → ℕ) (t : Types s C m) (z : V → Script V W K) :
    tally f (s.flatMap z) = ∑ i ∈ sons C m, tally f (z i) := by
  rw [← t.2,List.sum_toFinset _ t.1]
  clear t
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.flatMap_cons,tally_append,List.map_cons,List.sum_cons,ih]

def fine (D : Finset V) (keep : Mask V) (b : Entry V W K) :=
  if b.run.isSome then retired D keep b.scope b.hub*b.scope.card else 0

theorem child_sum (D : Finset V) (keep : Mask V) (a : V → Twig V K)
    (e : ∀ i ∈ C, m i ∈ sons C m) :
    (∑ i ∈ sons C m, ∑ j ∈ part C m i, lost D keep j (part C m i) i (a i)) =
    ∑ j ∈ C, lost D keep j (part C m (m j)) (m j) (a (m j)) := by
  conv_rhs => rw [← sum_fiberwise_of_maps_to e]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j y => ?_
  rw [(mem_part.mp y).2]

theorem fine_line (z : Outline v γ d u A S) :
    tally (fine D keep) S = ∑ i ∈ A.scope, lost D keep i A.scope A.hub A.tree := by
  induction z with
  | point | pair => simp [tally,fine,Manual.leaf,lost]
  | fork c w p g _ ih =>
    rw [tally_cons,tally_flat _ g.1,sum_congr rfl ih]
    simp only [fine,Manual.parent,family,lost,Option.isSome_some,if_true]
    rw [child_sum _ _ _ w.source,sum_add_distrib,sum_const,smul_eq_mul,mul_comm]

theorem fine_equal (s : Whole v γ d univ T S) (r : Forest P (inside univ) T L) :
    tally (fine D keep) S = dropped D keep T := by
  obtain ⟨l,z,t,y,rfl⟩ := s.layout
  rw [tally_flat _ t,sum_congr rfl fun i g => fine_line (y i g)]
  exact child_sum _ _ _ (fun _ => source r.toSurface)

end
end FastLDMI.Global.Seek

import FastLDMI.Global.Strip.Carry

/-! # Total sizes of active bands, with arbitrary marked coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Strip
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}


def portion (D C : Finset V) := (C ∩ D).card

def weight (D : Finset V) (b : Entry V W K) :=
  if b.follow then 0 else portion D b.scope

def permit (u : ℕ) (C : Finset V) :=
  Depot.level C + if u = Depot.level C then 0 else 1

theorem portion_sum (f : ∀ i ∈ C, m i ∈ sons C m) (D : Finset V) :
    (∑ i ∈ sons C m, portion D (part C m i)) = portion D C := by
  have y (C : Finset V) : portion D C = ∑ i ∈ C, if i ∈ D then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact congrArg Finset.card (by ext; simp)
  simp only [y]
  exact sum_fiberwise_of_maps_to f _

theorem permit_drop (x : D ⊆ C) : permit (Depot.level C) D ≤ Depot.level C := by
  have p := Depot.height x
  unfold permit
  split <;> omega

theorem permit_one (u : ℕ) (C : Finset V) : 1 ≤ permit u C := by
  unfold permit Depot.level;omega

theorem entry_weight (a : Outline v γ d u A S) (D : Finset V) :
    tally (weight D) S ≤ permit u A.scope * portion D A.scope := by
  induction a with
  | point | pair =>
    simp only [Seek.tally,List.map_singleton,List.sum_singleton,weight,Manual.leaf,
      Bool.false_eq_true,if_false]
    exact Nat.le_mul_of_pos_left _ (permit_one ..)
  | @fork u C h q l φ x a p order z m s f e y ih =>
    rw [tally_cons,tally_flat _ e.1]
    have t : (∑ i ∈ sons C x.m, tally (weight D) (z i)) ≤ Depot.level C*portion D C := by
      conv_rhs => rw [← portion_sum s.source,Finset.mul_sum]
      exact sum_le_sum fun i w => (ih i w).trans (Nat.mul_le_mul_right _ (permit_drop (smaller ..)))
    apply (Nat.add_le_add_left t _).trans
    simp only [weight,Manual.parent,decide_eq_true_eq,permit]
    split <;> simp [add_mul,add_comm]

theorem weight_bound (a : Whole v γ d univ T S) (y : Forest P (inside univ) T L)
    (D : Finset V) :
    tally (weight D) S ≤ (Depot.level (univ : Finset V)+1) * D.card := by
  obtain ⟨l,z,t,g,rfl⟩ := a.layout
  rw [tally_flat _ t]
  have f : ∑ i ∈ sons univ T.m, portion D (part univ T.m i) = D.card := by
    rw [portion_sum (fun _ => Small.source y.toSurface),portion,univ_inter]
  conv_rhs => rw [← f,Finset.mul_sum]
  apply sum_le_sum
  intro i p
  apply (entry_weight (g i p) D).trans
  apply Nat.mul_le_mul_right
  have := Depot.height (smaller univ T.m i)
  unfold permit family
  split <;> simp only <;> omega

theorem count_area (a : Whole v γ d univ T S) (y : Forest P (inside univ) T L) :
    tally (weight univ) S ≤ (Depot.level (univ : Finset V)+1) * Fintype.card V := by
  simpa using weight_bound a y univ

end
end FastLDMI.Global.Strip

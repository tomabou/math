import FastLDMI.Global.Delivery.Clip

/-! # Billing each discrete overlap to its true stage -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}

variable {g : Tag}

/-- If there is no actual hit of this level, the clipped term list
contributes zero bills at the indicated price. -/
theorem free (s : Stage V K) (C : Finset V) (i : V) (q : V → ℤ)
    (w : ∀ δ ∈ s.bands, key δ = g → Spans C q δ.coeff (q i) → s.covers δ i)
    (A : Matrix V W K) (r : ¬s.test.hit g.1 i) :
    debtAt (clip (s.emit A) g) C q (q i) = 0 := by
  classical
  refine List.sum_eq_zero fun x p => ?_
  obtain ⟨z,t,rfl⟩ := List.mem_map.mp p
  obtain ⟨k,n⟩ := List.mem_filter.mp t
  obtain ⟨δ,m,rfl⟩ := List.mem_map.mp k
  have e : key δ = g := beq_iff_eq.mp n
  change volume C q δ.coeff (q i) = 0
  rw [volume,if_neg]
  exact fun h => r ⟨δ,m,congrArg Prod.fst e,w _ m e h⟩

theorem coupon (h : Cheap γ S s) (p : Common l C) (d : l.IsChain Adjacent)
    (a : t ∈ l) (u : s ∈ l) (ci : i ∈ C) (A : Matrix V W K) (g : Tag) :
    debtAt (clip (s.emit A) g) C (t.order g.2) (t.order g.2 i) ≤
      γ * record Stage.test g.1 i s := by
  classical
  have w (δ) (m : δ ∈ s.bands) (e : key δ = g)
      (z : Spans C (t.order g.2) δ.coeff (t.order g.2 i)) : s.covers δ i := by
    subst g; exact inward h p d a u ci m z
  rw [record]
  split
  · rw [mul_one]
    exact (within s _ _ _ w A).trans (h.tall i (p _ ci _ u))
  exact (free s C i _ w A (by assumption)).le.trans (Nat.zero_le _)

def result : Pack V K → Matrix V W K → Matrix V W K
  | [], A => A
  | s::l, A => result l (s.image A)

def generated : Pack V K → Matrix V W K → List (Shot V W K)
  | [], _ => []
  | s::l, A => s.emit A ++ generated l (s.image A)

theorem result_add (l r₀ : Pack V K) (A : Matrix V W K) :
    result (l++r₀) A = result r₀ (result l A) := by
  induction l generalizing A with
  | nil => rfl
  | cons => rw [List.cons_append,result,result]; apply_assumption

theorem generated_add (l r₀ : Pack V K) (A : Matrix V W K) :
    generated (l++r₀) A = generated l A ++ generated r₀ (result l A) := by
  induction l generalizing A with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,generated,generated,result,ih,List.append_assoc]

end
end FastLDMI.Global.Delivery

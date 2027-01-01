import FastLDMI.Tier.WeakPrice.Finish

/-! # One final pass over the inter-root blocks -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}


open Pulse

def outside (v : Axis V) (g : V → V) (X : Matrix V V K) (i j : V) := do
  let t ← Pulse.cell X i j
  let u ← gate v g i j t
  fsub t u

theorem outside_time (v : Axis V) (g : V → V) (X : Matrix V V K) (i j : V) :
    (outside v g X i j).time ≤ 27 := by
  simp only [outside,bind_time,cell_time,gate_time,fsub]
  exact le_rfl

def finish (v : Axis V) (g : V → V) (w : Tiny.Work V K) := do
  let X ← ref w.links
  let B ← Pulse.fill v v (outside v g X)
  let x ← ref {w with links := B}
  Tiny.gather v x

theorem final_table (v : Axis V) (g : V → V) (X : Matrix V V K) :
    (Pulse.fill v v (outside v g X)).val = remainder g X := by
  ext i j
  simp only [fill_val,of_apply,outside,bind_val,cell_val,gate_val,fsub,
    remainder,Matrix.sub_apply,Sectional.diagonal]

theorem finish_ok (v : Axis V) (h : v.len ≤ n)
    (u : Original ξ x L) (d : Zone ξ m δ ξ.top.m w₀ M A)
    (s : ∀ i, ξ.mate i ≠ i → Dominates ξ.top w₀.output.q A i 0) :
    (finish v x.m w₀).Ensures
      (fun y => Tiny.Transition m δ ξ.Q ξ.bank x y L M (A * ξ.top.A⁻¹)) (100*(n+1)^2) := by
  rw [←u.roots]
  let w' := {w₀ with links := remainder ξ.top.m w₀.links}
  have f := Tiny.gather_time v w'
  have t := fill_time v v (outside_time v ξ.top.m w₀.links)
  unfold finish
  refine Ensures.mono ?_ (show 2+(6+v.len*(8+v.len*(27+4))+1+(2+(22+v.len*(8+v.len*23)))) ≤ 100*(n+1)^2 from ?_)
  · refine Pulse.local_read ?_
    refine Pulse.fixed (final_table ..) t ?_
    refine Pulse.local_read ?_
    refine ⟨?_,f⟩
    rw [Tiny.gather_value]
    have r := (u.repaired d s).rejoin u.cache
    rw [u.external_now d] at r
    exact r
  linarith [Nat.mul_le_mul h h,Nat.zero_le (n*n)]

end
end FastLDMI.Tier.WeakPrice

import FastLDMI.Global.Manual.Procedure

/-! # The recursive specification of one branch -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Manual
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {B L M : Matrix V V K} {q r : V → ℤ} {x : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A : Node V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}


def Valid (v : Axis V) (γ : ℕ) (d : Depot.Grid V W) (u R : ℕ)
    (C : Finset V) (m : V → V) (q : V → ℤ) (a : V → Twig V K) (f : Children V W K) :=
  ∀ i ∈ sons C m, (f i (part C m i)).Ensures (Outline v γ d u (family C m q a i))
    (4+time v.len R (part C m i))

variable {k₁ : Children V W K} {k₂ : ℕ → Children V W K}

theorem Valid.time_le (p : Valid v γ d u R C m q a k₁) (s₀ : Types s C m) :
    (scan v C m k₁ s).time ≤ work v.len R C m :=
  scan_ok s₀ (fun i t => (p i t).2) (fun i t => (p i t).1.count)

theorem crown_ok (u : ℕ) (b : h ∈ C) (w : Split C x.m)
    (p₀ : Prepared v γ d C h x φ l p)
    (y : Valid v γ d (Depot.level C) R C x.m x.q a (k₂ (Depot.level C))) :
    (crown v u C h q (.fork l φ x a) p k₂).Ensures
      (Outline v γ d u ⟨C,h,q,.fork l φ x a⟩)
      (work v.len R C x.m+80+42*v.len) := by
  have j : Types p.sheet.sons C x.m := by rw [← p₀.data.scope];exact p₀.data.list
  have f := order_ok v j p₀.best
  have t := y.time_le f.1.1
  have b' : C.card ≤ v.len := by rw [Axis.length_eq];exact card_le_univ _
  have h' := span_length v j.1
  have g : p.n.log2+1 = Depot.level C := by rw [p₀.amount];rfl
  constructor
  · simp only [crown,bind_val,ref_val,stamp_val,scan_val,p₀.data.scope,Depot.log_val,g,p₀.amount]
    exact .fork b w p₀ f.1 (fun i p => (y i p).1)
  have a' := Depot.log_le p.n
  have o := f.2
  have q' : p.n ≤ v.len := p₀.amount.le.trans b'
  simp only [crown,bind_time,bind_val,ref_val,ref_time,stamp_time,Depot.log_val,g,p₀.data.scope]
  omega

theorem child_real (w : ∀ i, inside C i →
      Real P (region (inside C) m (m i)) (m i) q L (a (m i)))
    (v : i ∈ sons C m) : Real P (inside (part C m i)) i q L (a i) := by
  have p := mem_sons.mp v
  have t := w _ p.1
  rw [p.2,← part_def] at t
  exact t

end
end FastLDMI.Global.Manual

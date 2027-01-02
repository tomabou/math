import NR15.Alight.Issue

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
variable {w : Mem ℕ} {K : Mem ℕ} {sl : Span} {S H : Finset ℕ} {j₀ : ℕ}
  {h : ℕ}
namespace Alight
variable {f₀ : Fees} {v' : Raw F X} {rate : ℕ} {g L₀ : Mem ℕ}
  {α₀ : Buckets.Table F} {η : ℝ}
variable {req : Req F X} {out : Output F X} {t₀ : ℕ}

theorem get_bundle (req : Req F X) (β : Bool) :
    get (bundle req) β = Buckets.run (kernel F) (Buckets.send (send req β)) := by cases β <;> rfl

theorem element_value (y : Normal b w) (g₀ : ∀ β, 0 < size f₀ β)
    (q : j ∈ Sponsor.rest (scope b lo hi) L₀)
    (l : k < Sponsor.want (length (baseQ f₀) b w) rate g j) (r : k < cutoff b w j) :
    let z := job (raw f₀ b D x₀ w lo K) hi rate L₀ g
    element (bundle z) j k = axis b D j (spot b w j k) := by
  let v := raw f₀ b D x₀ w lo K
  let z := job v hi rate L₀ g
  let i := cutoff b w j - (k+1)
  let β := ink b j
  let sl := seq b β
  have h₀ : i < cutoff b w j := by unfold i;omega
  have p₀ : i < sl.1 := h₀.trans_le (count_bound b _ β)
  have c := supports (D:=D) (x₀:=x₀) (K:=K) (f₀:=f₀) (g:=g) (rate:=rate) y β
    (lo:=lo) (hi:=hi) (L₀:=L₀)
  have m := c.hit (sl:=sl) (dr:=motor v) (g₀ β) (kernel F) (mem_filter.mpr ⟨q,rfl⟩)
    (k:=i) (by unfold i;omega) h₀ p₀
  have j₀ : addr v j k = i := by
    change heads b w j - (k+1) = _
    rw [y.eq]
  change vec (get (bundle z) β (addr v j k / size f₀ β) j) (pos v j k) = _
  rw [get_bundle,j₀]
  have e : pos v j k = spot b w j k := y.pos
  rw [e]
  exact m.trans (load_eq ..)

theorem supplied (y : Normal b w) (g₀ : ∀ β, 0 < size f₀ β)
    (f₁ : Firm b D) (p₀ : Passed b D lo K) (h₁ : Shown b D lo hi (sens.value x₀)) :
    Sponsor.Supplied (scope b lo hi) (length (baseQ f₀) b w) (wire b w lo (sens.value x₀))
      (hit b D w) rate g L₀
      ((test F X).value (bundle (job (raw f₀ b D x₀ w lo K) hi rate L₀ g))) := by
  intro j q k l m
  let v := raw f₀ b D x₀ w lo K
  let z := bundle (job v hi rate L₀ g)
  have e : pos v j k = spot b w j k := y.pos
  change (decide (k < heads b w j) && prior b lo K (marks b) (pos v j k) &&
    decide (element z j k ≠ 0)) = hit b D w j k
  rw [e,y.eq,Bool.eq_iff_iff]
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r,t⟩,u⟩
    have p := prior_reached f₁ p₀ (section_iff.mp (spot_in r)).1 t
    exact ⟨r,p,ne_of_eq_of_ne (element_value (D:=D) (x₀:=x₀) (K:=K) y g₀ q l r).symm u⟩
  rintro ⟨r,u⟩
  exact ⟨⟨r,hit_prior f₁ p₀ h₁ (mem_filter.mp q).1 r u m⟩,
    ne_of_eq_of_ne (element_value (D:=D) (x₀:=x₀) (K:=K) y g₀ q l r) u.2⟩

end Alight
end NR15.Gate

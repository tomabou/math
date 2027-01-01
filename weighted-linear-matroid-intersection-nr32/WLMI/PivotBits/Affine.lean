import WLMI.PivotBits.Bounds

/-!
# Affine updates at a common denominator

The height charge for a layer depends on fresh coefficient heights.
The previous state is counted once, regardless of fan-out.
-/
noncomputable section
namespace WLMI.PivotBits
open Height Finset Matrix
variable {K I J : Type} [Field K] {g : Gauge K} {a b t u : ℕ} {x y : K}
  {S C R : K → Prop}

/-- The same short denominator works for every element of a family. -/
def Joint (g : Gauge K) (S : K → Prop) (b : ℕ) :=
  ∃ d, d ≠ 0 ∧ g.short b d ∧ ∀ x, S x → g.short b (d*x)

def Cells (A : Matrix I J K) (x : K) := ∃ i j, A i j = x

theorem joint_cells (A : Matrix I J K) : Joint g (Cells A) b ↔ Table g A b := by
  constructor
  · rintro ⟨d,h₁,h₂,h₃⟩
    exact ⟨d,h₁,h₂,fun i j => h₃ _ ⟨i,j,rfl⟩⟩
  · rintro ⟨d,h₁,h₂,h₃⟩
    refine ⟨d,h₁,h₂,?_⟩
    rintro _ ⟨i,j,rfl⟩
    exact h₃ i j

theorem Joint.mono (h : Joint g S b) (he : b ≤ a) : Joint g S a := by
  obtain ⟨d,hd,hs,hx⟩ := h
  exact ⟨d,hd,g.mono he hs,fun x h => g.mono he (hx x h)⟩

theorem Joint.sub (h : Joint g S b) (he : ∀ x, R x → S x) : Joint g R b := by
  obtain ⟨d,hd,hs,hx⟩ := h
  exact ⟨d,hd,hs,fun x h => hx x (he x h)⟩

theorem Joint.both (hs : Joint g S b) (hc : Joint g C a) :
    Joint g (fun x => S x ∨ C x) (b+a+g.loss) := by
  obtain ⟨d,hd,hd',hx⟩ := hs
  obtain ⟨e,he,he',hy⟩ := hc
  refine ⟨d*e,mul_ne_zero hd he,g.times hd' he',?_⟩
  rintro x (h|h)
  · rw [mul_right_comm]; exact g.times (hx x h) he'
  · rw [mul_assoc]; exact g.times hd' (hy x h)

/-- A coefficient pool for one pivot. -/
def PivotCoeffs (A : Matrix I J K) (i : I) (e : J) (x : K) :=
  Cells A x ∨ x = (A i e)⁻¹

theorem pivotCoeffs {A : Matrix I J K} (h : Table g A b) (i : I) (e : J) :
    Joint g (PivotCoeffs A i e) (b+b+g.loss) := by
  refine ((joint_cells A).mpr h).both (C:=fun x => x = (A i e)⁻¹) ?_
  obtain ⟨d,h₁,h₂,h₃⟩ := h
  by_cases hn : A i e = 0
  · refine ⟨d,h₁,h₂,?_⟩
    rintro x rfl; rw [hn,_root_.inv_zero,mul_zero]; exact g.zero _
  refine ⟨d*A i e,mul_ne_zero h₁ hn,h₃ i e,?_⟩
  rintro x rfl; rw [mul_inv_cancel_right₀ hn]; exact h₂

/-- An affine circuit over old entries S, with fresh coefficient pool C. -/
inductive Gate (S C : K → Prop) : ℕ → K → Prop
  | zero : Gate S C 0 0
  | one : Gate S C 0 1
  | read {x : K} (h : S x) : Gate S C 0 x
  | pad {n x} (h : Gate S C n x) : Gate S C (n+1) x
  | neg {n x} (h : Gate S C n x) : Gate S C n (-x)
  | mul {n x y} (h : Gate S C n x) (hy : C y) : Gate S C (n+1) (y*x)
  | add {n x y} (h : Gate S C n x) (hy : Gate S C n y) : Gate S C (n+1) (x+y)

theorem Gate.mono (hx : Gate S C t x) (h : t ≤ u) : Gate S C u x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact ih.pad

theorem Gate.param (hx : C x) : Gate S C 1 x := by
  simpa only [mul_one] using (Gate.one (S:=S) (C:=C)).mul hx

theorem Gate.indicator (p : Prop) [Decidable p] : Gate S C 0 (if p then 1 else 0) := by
  split
  · exact .one
  · exact .zero

theorem Gate.sum (s : Finset I) {f : I → K} (h : ∀ i ∈ s, Gate S C t (f i)) :
    Gate S C (t+s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Gate.zero.mono (Nat.zero_le _)
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,← add_assoc]
    exact ((h _ (mem_insert_self ..)).mono (Nat.le_add_right ..)).add
      (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem Gate.frame (hx : Gate S C t x) {d e : K}
    (hd : g.short b d) (hc : g.short a e)
    (hs : ∀ x, S x → g.short b (d*x)) (he : ∀ x, C x → g.short a (e*x)) :
    g.short (b+t*(a+g.loss+1)) (d*e^t*x) := by
  induction hx with
  | zero => rw [mul_zero]; exact g.zero _
  | one => simpa using hd
  | read h => simpa using hs _ h
  | neg _ ih => rw [mul_neg]; exact g.neg ih
  | @pad n x _ ih =>
    rw [pow_succ,← mul_assoc,mul_right_comm (d*e^n) e x]
    apply g.mono _ (g.times ih hc)
    rw [Nat.succ_mul]; omega
  | @mul n x y _ hy ih =>
    rw [pow_succ,← mul_assoc d (e^n) e,mul_comm y x,mul_mul_mul_comm (d*e^n)]
    apply g.mono _ (g.times ih (he _ hy))
    rw [Nat.succ_mul]; omega
  | @add n x y _ _ ih ih' =>
    rw [pow_succ,← mul_assoc,mul_right_comm (d*e^n) e (x+y),mul_add (d*e^n) x y]
    apply g.mono _ (g.times (g.plus ih ih') hc)
    rw [Nat.succ_mul]; omega

/-- The entire new family may be stored together, at any time in a run. -/
theorem Joint.advance (hs : Joint g S b) (hc : Joint g C a)
    (h : ∀ x, R x → Gate S C t x) : Joint g R (b+t*(a+g.loss+1)) := by
  obtain ⟨d,hd,hd',hx⟩ := hs
  obtain ⟨e,he,he',hy⟩ := hc
  refine ⟨d*e^t,mul_ne_zero hd (pow_ne_zero _ he),?_,fun x hh =>
    (h x hh).frame hd' he' hx hy⟩
  simpa only [mul_one] using
    ((Gate.one (S:=S) (C:=C)).mono (Nat.zero_le t)).frame hd' he' hx hy

/-- Linear preprocessing, multiplication by the second transformed
operand, then linear postprocessing. -/
theorem bilinear {S' C' T : K → Prop} {s : ℕ}
    (hs : Joint g S b) (hc : Joint g C b) (ht : Joint g T a)
    (h₁ : ∀ x, S' x → Gate S T s x) (h₂ : ∀ x, C' x → Gate C T s x)
    (h₃ : ∀ x, R x → Gate (fun z => ∃ u v, S' u ∧ C' v ∧ z = u*v) T t x) :
    Joint g R ((b+s*(a+g.loss+1)) + (b+s*(a+g.loss+1)) + g.loss + t*(a+g.loss+1)) := by
  refine Joint.advance ?_ ht h₃
  obtain ⟨d,hd,hd',hx⟩ := hs.advance ht h₁
  obtain ⟨e,he,he',hy⟩ := hc.advance ht h₂
  refine ⟨d*e,mul_ne_zero hd he,g.times hd' he',?_⟩
  rintro _ ⟨u,v,hu,hv,rfl⟩
  rw [mul_mul_mul_comm]
  exact g.times (hx u hu) (hy v hv)

end WLMI.PivotBits

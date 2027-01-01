import WLMI.PivotBits.Profiles
import WLMI.Height.Frames

/-!
# Uniform height bounds for pivots, elimination and aspect reductions

All statements allow arbitrary pivot choices. The bound depends on the
original row count, never on the number of dictionaries, pivot choices or
tree depth. The same proofs apply to the rational and power-basis gauges.
-/
noncomputable section
namespace WLMI.PivotBits
open Matrix Gauss Height Finset
variable {I J H K : Type} [Field K] {m b a : ℕ} {g : Gauge K}
  {X Y : Matrix I J K} {A B : Sq K m}

/-- Partial sums inside a matrix product. -/
theorem product_entry {W : Matrix J H K} (hx : Table g X a) (hw : Table g W b)
    (s : Finset J) :
    Table g (.of fun i k => ∑ j ∈ s, X i j * W j k)
      (a+b+g.loss+s.card) := by
  obtain ⟨d,hd,hd',hx'⟩ := hx
  obtain ⟨e,he,he',hw'⟩ := hw
  refine ⟨d*e,mul_ne_zero hd he,g.mono (Nat.le_add_right _ _) (g.times hd' he'),?_⟩
  intro i k
  rw [Matrix.of_apply,mul_sum]
  apply g.sum_bound
  intro j _
  rw [mul_mul_mul_comm]
  exact g.times (hx' _ _) (hw' _ _)

theorem product [Fintype J] {W : Matrix J H K} (hx : Table g X a) (hw : Table g W b) :
    Table g (X*W) (a+b+g.loss+Fintype.card J) := by
  have eq : X*W = Matrix.of (fun i k => ∑ j, X i j * W j k) := by ext; rw [Matrix.mul_apply,Matrix.of_apply]
  rw [eq]
  simpa only [card_univ] using product_entry hx hw univ

theorem table_pad [DecidableEq I] (hx : Table g X b) : Table g (pad X) b := by
  obtain ⟨d,hd,hd',he⟩ := hx
  refine ⟨d,hd,hd',?_⟩
  intro i e
  cases e with
  | inl e => exact he i e
  | inr k =>
    change g.short b (d * (1 : Matrix I I K) i k)
    rw [Matrix.one_apply]
    split
    · rw [mul_one]; exact hd'
    · rw [mul_zero]; exact g.zero _

theorem table_aug (ha : Table g A b) : Table g (aug A) b := by
  obtain ⟨d,hd,hd',he⟩ := ha
  refine ⟨d,hd,hd',?_⟩
  have hi (u v : Fin m) : g.short b (d * (1 : Sq K m) u v) := by
    rw [Matrix.one_apply]
    split
    · rw [mul_one]; exact hd'
    · rw [mul_zero]; exact g.zero _
  rintro (i|i) (j|j)
  · exact he i j
  · exact hi i j
  · exact hi i j
  · change g.short b (d*0); rw [mul_zero]; exact g.zero _

def budget (g : Gauge K) (r b : ℕ) := r * (b + g.loss + r)

section Rows
variable [DecidableEq I] [Fintype I]

/-- Any prefix of a fallback, a digit search or a residual sweep. -/
theorem Trace.bound (t : Trace X Y) (hx : Table g X b) :
    Table g Y (budget g (Fintype.card I) b) := by
  obtain ⟨T,f,ht,hf,hm⟩ := t.frame
  obtain ⟨d,hd,hd',he⟩ := ((table_pad hx).frame.row ht).normal (f:=f) hf
  refine ⟨d,hd,hd',?_⟩
  intro i e
  rcases hm i with h|h
  · rw [h,mul_zero]; exact g.zero _
  · rw [h]; exact he _ _

/-- Every recursive input is controlled from the top of the tree. -/
theorem Local.bound (t : Local X A) (hx : Table g X b) :
    Table g A (budget g (Fintype.card I) b) := by
  obtain ⟨Y,r,c,h,rfl⟩ := t
  obtain ⟨d,hd,hd',he⟩ := h.bound hx
  exact ⟨d,hd,hd',fun i e => he (r i) (c e)⟩

end Rows

/-- Bound a partial or complete local generalized inverse. -/
theorem Sequential.bound (t : Sequential A B) (ha : Table g A b) :
    Table g B (budget g (m+m) b) := by
  have ht := Local.bound (Sequential.inverse t) (table_aug ha)
  rw [Fintype.card_sum,Fintype.card_fin] at ht
  obtain ⟨d,hd,hd',he⟩ := ht
  refine ⟨d,hd,hd',fun i e => ?_⟩
  simpa using g.neg (he i e)

/-- An ordered summary of any raw input prefix, after zero padding. -/
theorem tall {n : ℕ} {A P : Sq K (2^n)}
    (hp : Profile P) (ha : SameRelations A P) (hx : Table g A b) :
    Table g P (budget g (2^n + 2^n) b + b + g.loss + 2^n) := by
  obtain ⟨f,hf,hs⟩ := dyadic K n
  rw [eq_of_relations hp ha (hf A)]
  simpa only [Fintype.card_fin] using product (Sequential.bound (hs A) hx) hx

section Stream
variable [DecidableEq I] [Fintype I]

/-- The streaming update used on masked tensor aggregates. -/
def eraseRow (P : Matrix I I K) (V : Matrix I J K) (i : I) (e : J) :=
  Matrix.of fun u k => P u k - ((P*V) u e / (P*V) i e) * P i k

inductive Stream (V : Matrix I J K) : Matrix I I K → Prop
  | start : Stream V 1
  | step {P : Matrix I I K} (h : Stream V P) (i : I) (e : J) : Stream V (eraseRow P V i e)

theorem Stream.embed {P : Matrix I I K} (h : Stream X P) :
    Trace (pad X) (P * pad X) := by
  induction h with
  | start => rw [Matrix.one_mul]; exact .start
  | @step P h i e ih =>
    have eq : eraseRow P X i e * pad X = wipe (P * pad X) i (.inl e) := by
      ext u v
      simp only [eraseRow,wipe,Matrix.mul_apply,Matrix.of_apply,sub_mul,sum_sub_distrib]
      change _ - (∑ k, ((P*X) u e / (P*X) i e) * P i k * pad X k v) =
        _ - (P*X) u e * ((∑ k, P i k * pad X k v) / (P*X) i e)
      simp_rw [mul_assoc]
      rw [← mul_sum]
      ring
    rw [eq]
    exact ih.residual _ _

theorem Stream.bound {P : Matrix I I K} (h : Stream X P) (hx : Table g X b) :
    Table g P (budget g (Fintype.card I) b) := by
  have eq : (P * pad X).submatrix id (Sum.inr : I → J ⊕ I) = P := by
    ext i j
    change (P * (1 : Matrix I I K)) i j = P i j
    rw [Matrix.mul_one]
  rw [← eq]
  exact (h.embed.bound (table_pad hx)).select _

end Stream
end WLMI.PivotBits

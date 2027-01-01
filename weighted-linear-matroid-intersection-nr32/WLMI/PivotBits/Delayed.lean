import WLMI.PivotBits.Applications
import WLMI.PivotBits.GuardCode
import WLMI.PivotBits.Near
import WLMI.PivotBits.Rational
import WLMI.PivotBits.Tall

/-!
# Bounds for delayed records, logical factors and probing

All estimates use an arbitrary integral gauge. Use `Joint.reduced` for
reduced rational components and `Joint.coefficients` for the power basis.
-/
noncomputable section
namespace WLMI.PivotBits
open Gauss Height Matrix Finset
variable {K : Type} [Field K] {g : Gauge K} {r n d k l b a m τ : ℕ}

namespace Near
open Delay
variable {z : Box K r n k l}

/-- All stored entries plus both outer arrays, even if computed on demand. -/
inductive Values (z : Box K r n k l) : K → Prop
  | stored {x : K} (h : Stored z x) : Values z x
  | u (i t) : Values z (z.U i t)
  | v (t e) : Values z (z.V t e)

theorem values_gate : ∀ x, Values z x → Gate (Stored z) (Stored z) 2 x := by
  intro x hx
  cases hx with
  | stored h => exact (Gate.read h).pad.pad
  | u i t =>
    change Gate _ _ _ (leftEntry z.A i (z.items t))
    cases h : z.items t with
    | none => exact Gate.zero.pad.pad
    | some v =>
      obtain ⟨j,e,a,b⟩ := v
      simp only [leftEntry]
      refine ((Gate.read (.base i e)).mul (.a t j e a b h)).add ?_
      split
      · exact (Gate.read (.b t j e a b h)).pad
      · exact Gate.zero.pad
  | v t e =>
    change Gate _ _ _ (rightEntry z.A e (z.items t))
    cases h : z.items t with
    | none => exact Gate.zero.pad.pad
    | some v =>
      obtain ⟨j,f,a,b⟩ := v
      exact (Gate.read (.base j e)).pad.pad

theorem values (hz : Joint g (Stored z) b) :
    Joint g (Values z) (b+2*(b+g.loss+1)) :=
  hz.advance hz values_gate

/-- Left- and right-associated short probes, including arbitrary partial
sums, with common denominators. -/
theorem probe (hz : Joint g (Values z) b) (s : Finset (Fin k)) (t : Finset (Fin l)) :
    Table g (.of fun i j => ∑ u ∈ s, z.U i u * z.L u j) (b+b+g.loss+s.card) ∧
    Table g (.of fun i j => ∑ u ∈ s, z.W i u * z.V u j) (b+b+g.loss+s.card) ∧
    Table g (.of fun i j => ∑ u ∈ t, (z.U*z.L) i u * z.W u j)
      (b+b+g.loss+k+b+g.loss+t.card) ∧
    Table g (.of fun i j => ∑ u ∈ t, z.L i u * (z.W*z.V) u j)
      (b+(b+b+g.loss+k)+g.loss+t.card) ∧
    Table g (.of fun i j => ∑ u ∈ s, z.P i u * z.V u j) (b+b+g.loss+s.card) := by
  have hu : Table g z.U b := (joint_cells _).mp (hz.sub (by rintro _ ⟨i,j,rfl⟩; exact .u i j))
  have hv : Table g z.V b := (joint_cells _).mp (hz.sub (by rintro _ ⟨i,j,rfl⟩; exact .v i j))
  have hl : Table g z.L b := (joint_cells _).mp (hz.sub
    (by rintro _ ⟨i,j,rfl⟩; exact .stored (.l i j)))
  have hw : Table g z.W b := (joint_cells _).mp (hz.sub
    (by rintro _ ⟨i,j,rfl⟩; exact .stored (.w i j)))
  have hp : Table g z.P b := (joint_cells _).mp (hz.sub
    (by rintro _ ⟨i,j,rfl⟩; exact .stored (.p i j)))
  have hul := product hu hl
  have hwv := product hw hv
  rw [Fintype.card_fin] at hul hwv
  exact ⟨product_entry hu hl s,product_entry hw hv s,product_entry hul hw t,
    product_entry hl hwv t,product_entry hp hv s⟩

theorem rational {A : Mat ℚ r n} (hk : 0 < k) (hl : 0 < l)
    (ha : Table Height.rational A b) (xs : List (Fin r × Fin n)) {x : ℚ}
    (hx : Values (simulate (Delay.start hk hl A) xs).1 x) :
    let c := b+xs.length * rate Height.rational (budget Height.rational r b)
    WeightBits.Height x (c+2*(c+1)) :=
  (values (run hk hl ha xs)).reduced hx

end Near

namespace Wide
open Panel
variable {B : Pack K n d k} {w : Base K n d}

def Values (B : Pack K n d k) (x : K) :=
  (Factors B x ∨ Records B x) ∨ Cells (dict B) x

def cost (g : Gauge K) (n d k b m : ℕ) :=
  let a := chartCost g n d b
  ((b+2*m*stepCost g a) + 2*m*recordRate g k a b (2*m) + g.loss) + a + g.loss

variable [DecidableEq K] {z : Journal K n d k} {hk : 0 < k}
    {H : Press K l n d k τ} {α : WLMI.Flag.Alphabet K l}

theorem Accepted.values (hist : Accepted H α hk w z m)
    (hf : Exact H α) (hb : Joint g (BaseCells w) b) :
    Joint g (Values z.B) (cost g n d k b m) := by
  obtain ⟨hu,hv,ht⟩ := hist.height hf hb
  exact (hu.both hv).both ((joint_cells _).mpr ht)

theorem rational {z : Journal ℚ n d k} {w : Base ℚ n d}
    {H : Press ℚ l n d k τ} {α : WLMI.Flag.Alphabet ℚ l}
    (hist : Accepted H α hk w z m) (hf : Exact H α)
    (hb : Joint Height.rational (BaseCells w) b) {x : ℚ} (hx : Values z.B x) :
    WeightBits.Height x (cost Height.rational n d k b m) :=
  (hist.values hf hb).reduced hx

end Wide
end WLMI.PivotBits

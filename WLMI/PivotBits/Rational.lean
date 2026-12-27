import WLMI.PivotBits.Affine
import WLMI.Height.Decode
import WLMI.WeightBits.Propagation

/-!
# Reduced rational sizes for the pivot estimates

This includes all scalar slots of a delayed state, with the same
denominator for the whole state, and all decoded rational coefficients
when the program is run over a power basis.
-/
noncomputable section
namespace WLMI.PivotBits
open Height Matrix
variable {I J : Type} {b n H : ℕ} {S : ℚ → Prop}

private theorem of_abs {z : ℤ} (h : |z| ≤ 2^b) : z.natAbs ≤ 2^b := by
  have h' : (z.natAbs : ℤ) ≤ 2^b := by rwa [Int.natCast_natAbs]
  exact_mod_cast h'

theorem Joint.common (hs : Joint rational S b) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^b ∧ ∀ x, S x → WeightBits.AtDen d b x := by
  obtain ⟨_,hne,⟨d,hd,rfl⟩,hx⟩ := hs
  have hn : d ≠ 0 := by exact_mod_cast hne
  refine ⟨d.natAbs,Int.natAbs_pos.mpr hn,of_abs hd,?_⟩
  intro x h
  obtain ⟨z,hz,he⟩ := hx x h
  rcases le_total 0 d with hp|hp
  · refine ⟨z,of_abs hz,?_⟩
    rw [mul_comm,← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hp,he]
  · refine ⟨-z,by rw [Int.natAbs_neg]; exact of_abs hz,?_⟩
    rw [mul_comm,← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos hp,
      Int.cast_neg,neg_mul,he,Int.cast_neg]

theorem Joint.reduced (hs : Joint rational S b) {x : ℚ} (hx : S x) :
    WeightBits.Height x b := by
  obtain ⟨_,hp,hd,ha⟩ := hs.common
  exact (ha _ hx).height hp hd

theorem reduced_entry {A : Matrix I J ℚ} (ha : Entries A b) (i : I) (j : J) :
    WeightBits.Height (A i j) b :=
  ((joint_cells A).mpr ((rational_table A).mpr ha)).reduced ⟨i,j,rfl⟩

variable {K : Type} [Field K] [CharZero K] {θ : K} {c : Fin (n+1) → ℤ}

/-- Polynomial signed numerator and positive denominator lengths, including
rational coordinates of delayed buffers in a finite extension of ℚ. -/
theorem Joint.coefficients {T : K → Prop}
    (hc : ∀ i, |c i| ≤ 2^H) (he : θ^(n+1) = value θ c)
    (hi : UniqueCoords n θ) (ht : Joint (powerGauge hc he) T b)
    {v : Fin (n+1) → ℚ} (hv : T (evalRat θ v)) (i : Fin (n+1)) :
    WeightBits.Height (v i) ((n+1) * (b+n*(H+1)+(n+1))) := by
  let A : Matrix Unit Unit K := Matrix.of fun _ _ => evalRat θ v
  let C : Matrix (Fin (n+1)) (Unit × Unit) ℚ := Matrix.of fun i _ => v i
  have ha : Table (powerGauge hc he) A b := by
    obtain ⟨d,hd,hb,h⟩ := ht
    exact ⟨d,hd,hb,fun _ _ => h _ hv⟩
  exact reduced_entry (Table.decode hc he hi ha (T:=C) (fun _ _ => rfl)) i ((),())

end WLMI.PivotBits

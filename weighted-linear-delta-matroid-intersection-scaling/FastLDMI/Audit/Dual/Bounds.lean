import FastLDMI.Audit.Dual.Replay
import FastLDMI.Audit.Dual.Ceiling

/-!
# Explicit scalar bounds for the two kinds of callback

W is the original weight parameter in the call to the integer optimizer,
not the number of observation periods. The only additional quantities in
the carry bound are the old canopy's actual maximum price magnitude and
the total length of its old edges.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

def chargeLimit (n W : ℕ) : ℤ :=
  4 * ((Driver.Shield.width n W : ℤ) + base (quota n) + quota n)

def restoredLimit (n W Q L : ℕ) : ℤ :=
  2 * ((n : ℤ) * chargeLimit n W) + 2 * (Q : ℤ) + 3 * (L : ℤ)

variable {n W i : ℕ} {b : Fin i → ℤ} {P₀ : Entry.Canopy (Fin m) (Fin i) K}

theorem carry_range (bound : rangeBound b ≤ Driver.Shield.width n W)
    (P₀ : Entry.Canopy (Fin m) (Fin i) K) :
    (carryLimits n b P₀).unit ≤ chargeLimit n W ∧
    (carryLimits n b P₀).top ≤ restoredLimit n W (rangeBound P₀.q) P₀.tree.lengthSum ∧
    (carryLimits n b P₀).step ≤
      restoredLimit n W (rangeBound P₀.q) P₀.tree.lengthSum +
      ((P₀.tree.lengthSum : ℤ) + rangeBound P₀.q) := by
  have fee : (carryLimits n b P₀).unit ≤ chargeLimit n W := by
    simp only [Limits.unit,Limits.rounds,carryLimits,chargeLimit]
    omega
  have mass : (carryLimits n b P₀).mass ≤ (n : ℤ) * chargeLimit n W :=
    mul_le_mul_of_nonneg_left fee (by omega)
  have e : ((carryLimits n b P₀).dual : ℤ) =
      (P₀.tree.lengthSum : ℤ) + rangeBound P₀.q := by
    simp only [carryLimits,Nat.cast_add]
  have f : (carryLimits n b P₀).length = P₀.tree.lengthSum := rfl
  refine ⟨fee,?_⟩
  unfold Limits.step Limits.top restoredLimit
  omega

theorem Shift.operands (s : Shift l E x d y) (i : Fin t) :
    let δ := (results x d).out.2 i
    |(E.snap x).dual i| ≤ l.top ∧
      0 ≤ δ ∧ δ ≤ l.step ∧
      (E.snap x).dual i + δ = (E.snap y).dual i ∧
      |(E.snap x).dual i + δ| ≤ l.top := by
  have eq := s.equation i
  have le := (abs_le.mp (s.delta i)).2
  refine ⟨s.before.safe.cells i,?_,le,eq.symm,?_⟩
  · exact Int.natCast_nonneg (d (x.tree.pos i))
  · rw [← eq]
    exact s.after.safe.cells i

theorem Shift.carry (s : Shift (carryLimits n b P₀) E x d y)
    (bound : rangeBound b ≤ Driver.Shield.width n W) :
    let Q := rangeBound P₀.q
    let L := P₀.tree.lengthSum
    let R := restoredLimit n W Q L
    (∀ v, (d v : ℤ) ≤ R + ((L : ℤ) + Q)) ∧
    Box (E.face x).chart.fee (chargeLimit n W) ∧
    Box (E.snap x).dual R ∧ Box (E.snap y).dual R := by
  obtain ⟨u,p,v⟩ := carry_range bound P₀
  exact ⟨fun j => (s.width j).trans v,fun j => (s.before.fees j).trans u,
    fun j => (s.before.safe.cells j).trans p,fun j => (s.after.safe.cells j).trans p⟩

end FastLDMI.Audit.Dual

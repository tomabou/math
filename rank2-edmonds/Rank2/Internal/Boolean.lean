import Rank2.Internal.Simulation
import Rank2.Internal.Dfs
import Rank2.FastSpec
import Mathlib.NumberTheory.Bertrand
import Mathlib.FieldTheory.Finite.Basic

/-! Exact Boolean products at square matrix multiplication cost.
To prevent modular cancellation, count paths in the auxiliary index
alphabet of a prime order greater than the inner dimension. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.BoolMM
open Code Run Cut

abbrev Relation (m : ℕ) := Fin m → Fin m → Prop
abbrev square (m : ℕ) := Mat (Fin m) (Fin m)
abbrev request (m : ℕ) := Both (Edges m) (Edges m)
abbrev Product (m : ℕ) := Code (request m) (Edges m)

variable {m w h W H p : ℕ} {K : Type} [Field K] [DecidableEq K] {A : Wire} {x : A K}
    {g : Gauge K} {E F : Relation m}

def paths (E F : Relation m) (i j : Fin m) := ∃ t, E i t ∧ F t j

@[simp] theorem bit (E : Relation m) (i j : Fin m) : Scc.bits E i j = true ↔ E i j :=
  mem_included ..

omit [DecidableEq K] in
theorem small (g : Gauge K) (E : Relation m) : Low g 0 (Edges m) (Scc.bits E) :=
  fun _ _ => trivial

theorem edges {f : Fin m → Fin m → Code A Flag}
    (hf : ∀ i j, Tests g (f i j) x (E i j) w h) :
    Cost g (.tab fun i => .tab (f i)) x (Scc.bits E) (m*(m*(w+2)+2)) h := by
  have hc := Cost.table (I := Fin m) (B := Mask m) (v := Scc.bits E)
    (fun i => Cost.table (I := Fin m) (B := Flag) (v := Scc.bits E i)
      (fun j => (hf i j).flag _ (bit _ _ _)))
  rw [Fintype.card_fin] at hc; exact hc

theorem entry {f : Code A (Edges m)} (hf : Cost g f x (Scc.bits E) w h) (i j : Fin m) :
    Tests g ((f.atIdx i).atIdx j) x (E i j) (w+2+2) h :=
  Tests.make ((hf.get i).get j) (bit ..)

def matrix (K : Type) [Field K] (E : Relation m) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => if Scc.bits E i j then 1 else 0

theorem counts [Fact p.Prime] (hp : m < p) (i j : Fin m) :
    (matrix (ZMod p) E * matrix (ZMod p) F) i j ≠ 0 ↔ paths E F i j := by
  classical
  have he : (matrix (ZMod p) E * matrix (ZMod p) F) i j =
      ((Finset.univ.filter (fun t => E i t ∧ F t j)).card : ZMod p) := by
    rw [Matrix.mul_apply,← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h : E i t <;> by_cases k : F t j <;> simp [matrix,h,k]
  let S := Finset.univ.filter (fun t => E i t ∧ F t j)
  have hs : S.card < p := lt_of_le_of_lt (Finset.card_filter_le _ _) (by simpa using hp)
  have hz : (S.card : ZMod p) ≠ 0 ↔ 0 < S.card := by
    constructor
    · exact fun h => Nat.pos_of_ne_zero (fun e => h (by rw [e,Nat.cast_zero]))
    · intro h k
      have hk := ZMod.val_natCast_of_lt hs
      rw [k,ZMod.val_zero] at hk
      exact h.ne hk
  rw [he,hz,Finset.card_pos]
  simp [S,Finset.Nonempty,paths]

def encode (m : ℕ) : Code (Edges m) (square m) :=
  .tab fun i => .tab fun j => .cond (.atIdx (.atIdx .arg i) j) (.lit true) (.lit false)

def decode (m : ℕ) : Code (square m) (Edges m) :=
  .tab fun i => .tab fun j => Frag.opposite (.isZero (.atIdx (.atIdx .arg i) j))

theorem encode_ok (E : Relation m) :
    Cost (K := K) none (encode m) (Scc.bits E) (matrix K E) (m*(m*(6+2)+2)) 0 := by
  have hc := Cost.arg (g := (none : Gauge K)) (small _ E)
  have h (i j : Fin m) :
      Cost (K := K) none (.cond (.atIdx (.atIdx .arg i) j) (.lit true) (.lit false) :
        Code (Edges m) Scalar) (Scc.bits E) (matrix K E i j) 6 0 := by
    apply ((hc.get i).get j).cond (w' := 1) (h' := 0)
    simp only [matrix,Matrix.of_apply]
    cases Scc.bits E i j <;> exact ⟨⟨rfl,le_rfl,le_rfl⟩,le_rfl⟩
  have hu := Cost.table (I := Fin m) (B := Table (Fin m) Scalar)
    (v := fun i j => matrix K E i j) (fun i => Cost.table (I := Fin m) (B := Scalar)
      (v := fun j => matrix K E i j) (h i))
  rw [Fintype.card_fin] at hu; exact hu

theorem decode_ok [Fact p.Prime] (hp : m < p) (E F : Relation m) :
    Cost (K := ZMod p) none (decode m) (matrix (ZMod p) E * matrix (ZMod p) F)
      (Scc.bits (paths E F)) (m*(m*(7+2)+2)) 0 := by
  let N := matrix (ZMod p) E * matrix (ZMod p) F
  have hc := Cost.arg (A := square m) (x := N) (g := (none : Gauge (ZMod p)))
    (h := 0) (fun _ _ => le_rfl)
  exact edges fun i j => ((Tests.make ((hc.get i).get j).test
    decide_eq_true_iff).opposite).iff (counts hp i j)

end Rank2.Internal.BoolMM

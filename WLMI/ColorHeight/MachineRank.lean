import WLMI.ColorHeight.MachinePrices
import WLMI.ThreadBits.DenseChart
import WLMI.BodyHeight.ThinRates

/-! # Real scales and transport of rank operands into the lifts -/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight WLMI.Flag Twin
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {k j q r m t : ℕ} {x : V}

def Ranks (k : ℕ) (p : Flag.Price q) := ∀ i, costReal (p i) ≤ 2^k

theorem Ranks.args {p : Flag.Price q} (h : Ranks k p) :
    Args (Priced k) (rankRepr p) :=
  .array fun i => .prod (.real (h (i,false))) (.real (h (i,true)))

theorem Ranks.mono {p : Flag.Price q} (h : Ranks j p) (hj : j ≤ k) : Ranks k p :=
  fun i => (h i).trans (Nat.pow_le_pow_right (by decide) hj)

theorem Ranks.rates {p : Flag.Price q} (h : Ranks k p) (D : Family K (q+m)) :
    Args (Priced k) (.array (fun i : Fin m => .real (Flag.rates D p i))) := by
  apply Args.array
  intro i
  apply Args.real
  change costReal (max 0 (Flag.high p (meet D i))) ≤ 2^k
  rw [max_def]
  split
  · unfold Flag.high
    cases hs : Flag.seek p (Flag.meet D i) with
    | none => exact price_zero _
    | some v =>
      change costReal (-real v.1) ≤ 2^k
      rw [(Flag.high_mem hs).2]
      exact h _
  · exact price_zero _

theorem Ranks.see {p : Flag.Price q} (h : Ranks k p) (T : Skin.Lens K (q+m) r t)
    (D : Skin.Board K (q+m) r) :
    Args (Priced k) (.array (fun i : Fin m => .real (Skin.see T D p i))) := by
  apply Args.array
  intro i
  apply Args.real
  change costReal (Skin.see T D p i) ≤ 2^k
  rcases see_selected T D p i with he|⟨j,he⟩
  · rw [he]; exact price_zero _
  · rw [he]; exact h _

theorem Machine.doublings (C : Machine K) (j : ℕ) (x : V) :
    C.out (powTree j) x = .real (2^j) := by
  induction j with
  | zero =>
    rw [powTree,C.out_atom (o:=.one) rfl,pow_zero]
    rfl
  | succ j ih =>
    rw [powTree,C.out_seq,ih,C.out_seq,C.out_pair,C.out_copy,C.out_atom (o:=.add) rfl]
    change Value.real ((2:ℝ)^j + 2^j) = Value.real ((2:ℝ)^(j+1))
    rw [pow_succ,mul_two]

theorem Machine.doubling_plain (j : ℕ) :
    PivotBits.TraceCheck.plain (powTree j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [powTree,PivotBits.TraceCheck.plain,ih]; rfl

theorem Laws.scaled (L : Laws C) {X : Type} {f : X → ℝ} {t : ℕ} (p : Model.Build K f t)
    (j : ℕ) (hj : j ≤ k) (hp : C.safe k (tree p.program) x) :
    C.safe k (tree (Model.Build.rt (Flag.powerOfTwo j) p).program) x := by
  change C.safe k (.seq (.pair (tree (Flag.powerOfTwo (K:=K) (X:=X) j).program)
    (tree p.program)) (.atom .rtimes)) x
  rw [pow_tree]
  apply C.seq (C.pair (C.free (Machine.doubling_plain _)) hp)
  rw [C.out_pair,C.doublings]
  apply L.real_times
  left
  change costReal ((2:ℝ)^j) ≤ 2^k
  have h2 : WeightBits.Height (2:ℚ) 1 := by unfold WeightBits.Height; decide
  simpa using price_cast (((h2.pow j).mono (show 1*j ≤ k by omega)))

end WLMI.ThreadBits

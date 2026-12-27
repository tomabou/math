import WLMI.NumberHeight.Protection

/-! # Each summand or multiplier is computed independently of the current accumulator -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}
open ColorHeight
set_option linter.unusedSectionVars false

inductive Combiner : {Y : Ty} → Op (Y ⊗ₜ Y) Y → Prop
  | add : Combiner .add
  | mul : Combiner .mul
  | kadd : Combiner .kadd
  | kmul : Combiner .kmul

variable {o : Op (Y ⊗ₜ Y) Y} {v : Expr (X ⊗ₜ .nat) Y}

theorem Combiner.basic (u : Combiner o) : ColorHeight.Basic o := by cases u <;> trivial

theorem Combiner.bound (u : Combiner o) (e : g.loss ≤ i) {x y : Y.val K N}
    (hx : Stored g N a Y x) (hy : Fits g N b Y y) :
    Stored g N (a+(b+i+1)) Y (o.eval (x,y)) := by
  cases u with
  | add =>
    apply natural
    have ha : (x:ℕ) ≤ 2^a := hx.fits
    have hb : (y:ℕ) ≤ 2^b := hy
    have ez := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right a b)
    have ew := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left b a)
    change (x:ℕ) + y ≤ _
    refine (Nat.add_le_add (ha.trans ez) (hb.trans ew)).trans ?_
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  | mul =>
    apply natural
    have ha : (x:ℕ) ≤ 2^a := hx.fits
    have hb : (y:ℕ) ≤ 2^b := hy
    refine (Nat.mul_le_mul ha hb).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  | kadd => exact field ((Size.add hx.fits hy).mono (by omega))
  | kmul => exact field ((Size.mul hx.fits hy).mono (by omega))

def gather (o : Op (Y ⊗ₜ Y) Y) (v : Expr (X ⊗ₜ .nat) Y) : Step X Y :=
  .seq (.pair (.seq (.atom .snd) (.atom .snd))
    (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))) v)) (.atom o)

theorem gather_control (u : Combiner o) (hv : Controlled v) : Controlled (gather o v) :=
  .seq (.pair (.seq (.atom trivial) (.atom trivial))
    (.seq (.pair (.atom trivial) (.seq (.atom trivial) (.atom trivial))) hv)) (.atom u.basic)

theorem gather_linear (u : Combiner o) (hv : Tame v) : Linear (gather o v) := by
  obtain ⟨f,hf,pf⟩ := hv
  refine ⟨_,(hf.add .id).add (.const 1),?_⟩
  intro K _ _ g N i s w h e x hx t ht b y hy
  exact u.bound e.loss hy (pf h e (x,t) (by rw [Fits]; exact ⟨hx,e.value ht.le⟩)).2

end WLMI.NumberHeight

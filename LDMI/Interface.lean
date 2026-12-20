import LDMI.Compile
import LDMI.Run

/-!
## 公開インターフェース
表現体 K については零判定を受け取る。重みの体 W だけに順序を要求する。
三つの添字数から生成されるコードには行列、ツイスト、重みの値を渡していない。
これらは実行時に Instance として渡す。
-/
namespace LDMI
variable {K W : Type} [Field K] [Field W] [LinearOrder W]

/-- No order on the representation field or conversion between the
two scalar sorts is required. -/
def primitives (W : Type) [Field W] [LinearOrder W] (zero : K → Bool) : Ops K W :=
  ⟨0,1,(·+·),(·-·),(·*·),zero,Inv.inv,0,(·+·),(·-·),(·/2),fun x y => decide (x ≤ y)⟩

def ZeroOracle (z : K → Bool) : Prop := ∀ a, z a = true ↔ a = 0

/-- Decidability for the mathematical definitions. The code itself
uses the supplied one-argument oracle, as ensured by compatible. -/
def ZeroOracle.equality {z : K → Bool} (h : ZeroOracle z) : DecidableEq K :=
  fun a b => decidable_of_iff (z (a - b) = true) ((h _).trans sub_eq_zero)

theorem compatible [DecidableEq K] (W : Type) [Field W] [LinearOrder W]
    {z : K → Bool} (h : ZeroOracle z) : arithmetic K W = primitives W z := by
  have e : (fun a : K => decide (a = 0)) = z := by
    funext a
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (h a).symm)
  unfold arithmetic primitives
  rw [e]

/-- The function index is the denotation certified by the program.
Only the second component supplies instructions to the evaluator. -/
abbrev Algorithm : Type 1 :=
  (K W : Type) → [Field K] → [Field W] → [LinearOrder W] →
  (z : K → Bool) → ZeroOracle z → (n x y : ℕ) →
    Σ f : Instance n x y K W → Result n x y, Code (primitives W z) f

def solver : Algorithm := fun K W _ _ _ z h n x y => by
  letI := h.equality
  refine ⟨fun I => compute I,?_⟩
  exact (compatible W h) ▸ (program K W n x y).code

def inputWords (K W : Type) (n x y : ℕ) :=
  let v := grid K W n x y
  3 + (Range.input v.pub v.l v.r).layout.words

theorem inputWords_bound (K W : Type) (n x y : ℕ) :
    inputWords K W n x y ≤ (scale K W n x y).cap 3 28 := by
  let m := scale K W n x y
  let v := grid K W n x y
  have h := (Range.input v.pub v.l v.r).ok.trans (m.mono (by decide : 2 ≤ 3) le_rfl)
  change 3 + (Range.input v.pub v.l v.r).layout.words ≤ m.cap 3 (3+25)
  rw [Scale.cap,Nat.add_mul]
  exact Nat.add_le_add (m.const 3 3) h

omit [Field K] [Field W] [LinearOrder W] in
theorem cast_bounds {A B : Type} {f : A → B} {o p : Ops K W} (e : o = p)
    (u : Code o f) (D : Dimensions) (L : ℕ) :
    (e ▸ u : Code p f).bound = u.bound ∧ (e ▸ u : Code p f).space = u.space ∧
    (e ▸ u : Code p f).nodes = u.nodes ∧ ((e ▸ u : Code p f).short D L ↔ u.short D L) ∧
    (e ▸ u : Code p f).control = u.control := by
  cases e
  exact ⟨rfl,rfl,rfl,Iff.rfl,rfl⟩

end LDMI

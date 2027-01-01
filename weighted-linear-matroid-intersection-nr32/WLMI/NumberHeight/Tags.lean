import WLMI.ThreadBits.FitLaws
import WLMI.BodyHeight.Signed

/-! # Bounds on natural leaves of index arithmetic -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false

open WeightBits (Inside)

def Clean (b : ℕ) (x : V) : Prop := ∀ ⦃i : ℕ⦄, WLMI.WeightBits.Inside (.nat i) x → i ≤ 2^b

namespace Clean

theorem mono (f : Clean b x) (e : b ≤ a) : Clean a x :=
  fun ⦃_⦄ h => (f h).trans (Nat.pow_le_pow_right (by decide) e)

theorem nat (f : n ≤ 2^b) : Clean b (.nat n) := by
  intro i h; cases h; exact f

theorem prod (f : Clean b x) (e : Clean b y) : Clean b (.prod x y) := by
  intro i h; cases h with
  | fst h => exact f h
  | snd h => exact e h

theorem fst (f : Clean b x) : Clean b x.fst := by
  cases x <;> simp only [Value.fst] <;> intro i h <;> first | exact f (.fst h) | cases h

theorem snd (f : Clean b x) : Clean b x.snd := by
  cases x <;> simp only [Value.snd] <;> intro i h <;> first | exact f (.snd h) | cases h

theorem number (f : Clean b x) : x.natural ≤ 2^b := by
  cases x <;> simp only [Value.natural] <;> first | exact Nat.zero_le _ | exact f .here

theorem full (f : Clean b x) : Clean b (.full x) := by
  intro i h; cases h with | full h => exact f h

theorem maybe (f : Clean b x) (e : x.maybe = some y) : Clean b y := by
  cases x <;> simp [Value.maybe] at e
  subst y
  exact fun ⦃_⦄ h => f (.full h)

theorem empty : Clean b .empty := by intro i hi; cases hi

theorem array {a : Fin n → V} (f : ∀ i, Clean b (a i)) : Clean b (.array a) := by
  intro i hi; cases hi with | array j hj => exact f j hj

theorem stack {a : List V} (f : ∀ v ∈ a, Clean b v) : Clean b (.stack a) := by
  intro i hi; cases hi with | stack h e => exact f _ h e

theorem read (f : Clean b x) (i : ℕ) : Clean b (x.read i) := by
  cases x <;> simp only [Value.read] <;> try (intro j h; cases h)
  split
  · exact fun ⦃_⦄ h => f (.array _ h)
  · intro j h; cases h

end Clean

def AfterFold (eval : Twin.Tree → V → V) :=
  ∀ {p q x n} (I : ℕ → V → Prop), I n (eval p x) →
    (∀ i, i < n → ∀ y, I (i+1) y → I i (eval q (.prod x (.prod (.nat i) y)))) →
      I 0 (eval (.fold n p q) x)

open BodyHeight

theorem after_regular : AfterFold out := by
  intro p q x n I hi f
  let g := fun (i : Fin n) y => observe q (.prod x (.prod (.nat i.val) y))
  have loop (m : ℕ) (hm : m ≤ n) (v : V) (hv : I m v) :
      I 0 (Journal.countdown g m hm v).erase.eval.1 := by
    induction m generalizing v with
    | zero => exact hv
    | succ m ih =>
      rw [Journal.countdown,out_delay,result_bind]
      exact ih _ _ (f m hm v hv)
  unfold out
  rw [observe,out_delay,Journal.fold,result_bind]
  exact loop n le_rfl _ hi

theorem after_mapped (g : Instruction → Twin.Tree) (u : ℕ) (z : V) :
    AfterFold (value g u z) := by
  intro p q x n I hi f
  simp only [value,compile,delay_out]
  apply after_regular I
  · simpa only [value,wrap,delay_out] using hi
  intro i h y hy
  simpa only [value,feed,wrap,delay_out,swap_result] using f i h y hy

structure Numbers (C : Machine K) : Prop where
  laws : Laws C
  fit : FitLaws C
  fold : AfterFold C.out
  field : ∀ b (x : K), Clean b (C.code x)

end WLMI.ThreadBits.Indexing

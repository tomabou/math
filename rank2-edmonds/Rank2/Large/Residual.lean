import Rank2.Large.ChartHeight
import Rank2.Large.Append
import Rank2.Large.Interface
import Rank2.Large.Test

/-! A residual table P*A grows by receiving one more column x.
Its update requires the residual v=P*x and a row of the current
table. Neither P nor a basis of the input span is needed as a separate
table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Residual
open Matrix Run Code Cache
variable {E I K : Type} [Field K] [DecidableEq K] [Fintype E] [Fintype I]
  {s b N t H : ℕ} {g : Gauge K} {A : Matrix E I K} {J : Finset E}
  {V : Submodule K (E → K)} {P : Matrix E E K}
  {m : MM.Product E I (Fin s)} {T : Cache.Data E I K s}

def scalarH (N b : ℕ) := multH N (chartBound N b) b
def storeH (N b : ℕ) := 2*scalarH N b + 7
def peak (N H b : ℕ) := readH N (storeH N b) + flushH N H (storeH N b) + storeH N b
def cost (N s : ℕ) := N*(readCost s+30)+5

structure Limits (m : MM.Product E I (Fin s)) (g : Gauge K) (A : Matrix E I K)
    (N b t H : ℕ) : Prop where
  valid : MM.Valid m t H
  small : Small g b A
  rows : Fintype.card E ≤ N
  cols : Fintype.card I ≤ N
  pos : 0 < s
  chunk : s ≤ N

structure Holds (g : Gauge K) (N b : ℕ) (A : Matrix E I K) (P : Matrix E E K)
    (J : Finset E) (V : Submodule K (E → K)) (T : Cache.Data E I K s) : Prop where
  chart : Chart P J V
  span : Generated g b V
  table : T.total = P*A
  good : T.Good g (storeH N b) (J.card%s)

variable [DecidableEq E]

omit [DecidableEq K] in
theorem table_small (hl : Limits m g A N b t H)
    (hc : Chart P J V) (hv : Generated g b V) :
    Small g (scalarH N b) (P*A) :=
  (hc.small hv hl.rows).mul hl.small hl.rows hl.rows hl.cols

omit [DecidableEq K] in
theorem height_vec (hl : Limits m g A N b t H) (hf : Holds g N b A P J V T)
    {x : E → K} (hx : ∀ i, height g (x i) ≤ b) (j : E) :
    height g ((P *ᵥ x) j) ≤ scalarH N b := by
  let B : Matrix E Unit K := Matrix.of fun i _ => x i
  have hb : Small g b B := fun i _ => hx i
  have hu := (hf.chart.small hf.span hl.rows).mul hb hl.rows hl.rows
    (show Fintype.card Unit ≤ N by simp; exact hl.pos.trans_le hl.chunk)
  exact hu j ()

omit [DecidableEq E] [DecidableEq K] [Fintype E] in
theorem into_small {x : E → K} (hx : ∀ i, height g (x i) ≤ scalarH N b) (j i : E) :
    height g (into x j i) ≤ storeH N b := by
  have he : into x j i = (0-x i)/x j := by
    simp [into,div_eq_mul_inv,mul_comm]
  rw [he]
  have h₁ := height_sub (height_zero g) (hx i)
  obtain ⟨_,ha⟩ := Fits.of_height h₁
  obtain ⟨_,hb⟩ := Fits.of_height (hx j)
  obtain ⟨_,hc⟩ := ha.div hb
  exact hc.height_le.trans (by unfold storeH; omega)

abbrev Packet (E I : Type) (s : ℕ) := Both (Tape E I s) (Table E Scalar)

def scale (j i : E) : Code (Packet E I s) Scalar :=
  .divide (.sub (.lit false) (.atIdx .snd i)) (.atIdx .snd j)

def factors (j : E) : Code (Packet E I s)
    (Both (Table E Scalar) (Table I Scalar)) :=
  .pair (.tab (scale j)) (.tab fun i => .seq .fst (entry s j i))

omit [DecidableEq E] [Fintype I] in
theorem scale_meets {x : E → K} (hx : ∀ i, height g (x i) ≤ scalarH N b) (j i : E)
    (T : Cache.Data E I K s) :
    Meets ((scale j i).run (height g) (T.tape,x)) (into x j i) 8 (peak N H b) := by
  have he : Arith.div.eval (Arith.sub.eval 0 (x i)) (x j) = into x j i := by
    by_cases hn : x j = 0 <;> simp [into,Arith.eval,hn,div_eq_mul_inv,mul_comm]
  have hr : Meets ((Code.snd : Code (Packet E I s) _).run (height g) (T.tape,x)) x
      0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hz : Meets ((Code.lit false : Code (Packet E I s) Scalar).run (height g) (T.tape,x)) 0 1 2 :=
    ⟨rfl,le_rfl,height_zero _⟩
  have ha := op_meets .sub hz (atIdx_meets i hr) (H := peak N H b)
    (by unfold peak storeH; omega) (Nat.zero_le _)
    ((height_sub (height_zero g) (hx i)).trans (by unfold peak storeH; omega))
  rw [← he]
  exact op_meets .div ha (atIdx_meets j hr) le_rfl (Nat.zero_le _)
    (by rw [he]; exact (into_small hx j i).trans (by unfold peak; omega))

omit [DecidableEq E] in
theorem factors_meets (hl : Limits m g A N b t H) (hf : Holds g N b A P J V T)
    {x : E → K} (hx : ∀ i, height g (x i) ≤ scalarH N b) (j : E) :
    Meets ((factors j).run (height g) (T.tape,x)) (into x j,T.total.row j)
      (N*(readCost s + 12)) (peak N H b) := by
  have hr := entry_meets hf.good hl.rows hl.cols hl.chunk j
  have ht : Meets ((Code.fst : Code (Packet E I s) _).run (height g) (T.tape,x))
      T.tape 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine (pair_meets (Code.tab_meets (fun i => scale_meets (H := H) hx j i T))
    (Code.tab_meets (fun i => seq_meets ht (hr i)))).weaken ?_ ?_
  · rw [Nat.zero_add]
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ hl.rows)
      (Nat.mul_le_mul_right _ hl.cols)).trans (by ring_nf; exact le_rfl)
  · unfold peak; omega

end Rank2.Large.Residual

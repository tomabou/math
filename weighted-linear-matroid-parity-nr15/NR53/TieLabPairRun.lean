import NR53.DelayGoal
import NR53.Charge
import NR53.Loops

/-! A column table and a separate array of paired column identifiers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Paired
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]
    {r p n W : ℕ} {ε : ℝ}

section

abbrev Data (F : Type) := Input F × Mem ℕ

def arrange (x : Data F) : Input F :=
  let r := x.1.rows
  let p := x.1.pairs
  let m := if 0 < p then r else 0
  let n := if 0 < r then 2*p else 0
  (x.1.1,rectangle m n (fun i j => x.1.2.1 i (x.2 j)),x.1.2.2)

variable (A : Matrix (Fin r) (Fin n) F) (w : Fin p → ℤ) (π : Fin p × Bool ≃ Fin n)

def data : Data F :=
  (((r,p),fun i j => if a : i < r then
      if b : j < n then A ⟨i,a⟩ ⟨j,b⟩ else 0
    else 0,fun i => if a : i < p then w ⟨i,a⟩ else 0),
    fun j => if h : j/2 < p then (π (⟨j/2,h⟩,decide (j%2 = 1))).val else 0)

theorem data_weight : (arrange (data A w π)).weight = w := by
  funext i
  exact dite_eq_left i.isLt

theorem data_matrix : (arrange (data A w π)).matrix = A.submatrix id π := by
  apply Matrix.ext
  intro (i : Fin r) (j : Fin p × Bool)
  change rectangle (if 0 < p then r else 0) (if 0 < r then 2*p else 0)
    (fun a b => (data A w π).1.2.1 a ((data A w π).2 b)) i.val
      (2*j.1.val+leg j.2) = A i (π j)
  have x : 0 < r := Nat.zero_lt_of_lt i.isLt
  have y : 0 < p := Nat.zero_lt_of_lt j.1.isLt
  have l : 2*j.1.val+leg j.2 < 2*p := by unfold leg;split <;> omega
  rw [ite_eq_left x,ite_eq_left y,rectangle_in _ i.isLt l]
  rcases j with ⟨j,b⟩
  cases b <;> simp [data,leg,Nat.mul_add_div,i.isLt,j.isLt]

end

/-! Read one column identifier and one matrix entry for each position of the paired table. -/
def cells (r p : ℕ) :=
  ((if 0 < p then r else 0)+1)*((if 0 < r then 2*p else 0)+1)

theorem charged_arrange (F : Type) [Field F] [DecidableEq F] :
    ∃ C : ℕ, Computes F (arrange (F:=F)) (fun x => C*cells x.1.rows x.1.pairs) := by
  have a := Fixed.var (F:=F) (X:=Data F)
  have d := a.fst.fst
  have z := Fixed.num (F:=F) (X:=Data F) 0
  have v := Fixed.var (F:=F) (X:=(Data F × ℕ) × ℕ)
  have g := (v.fst.fst.fst.snd.fst.get v.fst.snd).get (v.fst.fst.snd.get v.snd)
  obtain ⟨c,h⟩ := Fixed.rectangle
    (Fixed.by_test (z.lt d.snd) d.fst z)
    (Fixed.by_test (z.lt d.fst) ((Fixed.num 2).times d.snd) z) g
  obtain ⟨C,hC⟩ := d
  obtain ⟨D,hD⟩ := a.fst.snd.snd
  refine ⟨C+c+D,?_⟩
  simp only at h
  apply (hC.pair (h.pair hD)).mono
  intro x
  unfold cells Input.rows Input.pairs
  ring_nf
  omega

/-! Absorb the paid column rearrangement without changing either exponent. -/
theorem within_insert {C D d t b : ℕ} (a : 0 < ε) (v : Within ε C d r p W t)
    (u : b ≤ D*cells r p) : Within ε (C+4*D) d r p W (b+t) := by
  unfold Within at v ⊢
  split
  next e =>
    rw [ite_eq_left e] at v
    have l : cells r p = 1 := by
      rcases e with h|h <;> simp [cells,h]
    rw [l,mul_one] at u
    omega
  next e =>
    rw [ite_eq_right e] at v
    have x : 0 < r := by omega
    have y : 0 < p := by omega
    have l : cells r p ≤ 4*(2*p)*r := by
      rw [cells,ite_eq_left x,ite_eq_left y]
      refine (Nat.mul_le_mul (show r+1 ≤ 2*r by omega)
        (show 2*p+1 ≤ 2*(2*p) by omega)).trans_eq ?_
      ring
    have h : (b:ℝ) ≤ D*(4*(2*p)*r:ℝ) := by exact_mod_cast u.trans (Nat.mul_le_mul_left D l)
    have q : (r:ℝ) ≤ (r:ℝ)^((5:ℝ)/3+ε) :=
      Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr x) (by linarith)
    have f : (1:ℝ) ≤ (logFactor (2*p+r):ℝ)^d :=
      one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _))
    have g : (1:ℝ) ≤ logFactor W := Nat.one_le_cast.mpr (logFactor_pos _)
    have k := (q.trans (le_mul_of_one_le_right (by positivity) f)).trans
      (le_mul_of_one_le_right (by positivity) g)
    have w := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left k (show 0 ≤ 4*(2*(p:ℝ)) by positivity))
      (Nat.cast_nonneg (α:=ℝ) D)
    rw [Nat.cast_add]
    apply (add_le_add (h.trans w) v).trans_eq
    push_cast
    ring

/-! A bijection from the two legs of every pair numbers each original column exactly once. -/
theorem pair_count (π : Fin p × Bool ≃ Fin n) : n = 2*p := by
  have e := Fintype.card_congr π
  simpa [Nat.mul_comm] using e.symm

theorem rank_criterion (A : Matrix (Fin r) (Fin n) F)
    (π : Fin p × Bool ≃ Fin n) (J : Selection p) :
    Free (A.submatrix id π) J ↔
      (A.submatrix id (fun j : ↥J × Bool => π (j.1.val,j.2))).rank = 2*J.card :=
  Iff.rfl

/-! Preserve the signed charges and each original pair index. -/
section
variable (A : Matrix (Fin r) (Fin n) F) (w : Fin p → ℤ) (π : Fin p × Bool ≃ Fin n)

theorem input_bound (a : ∀ i, (w i).natAbs ≤ W) :
    (arrange (data A w π)).bounded W := by
  intro i
  exact (congrArg Int.natAbs (congrFun (data_weight A w π) i)).trans_le (a i)

theorem input_correct (u : Mem Bool) (b : (arrange (data A w π)).correct u) :
    Optimal (A.submatrix id π) w (univ.filter (fun i : Fin p => u i.val)) := by
  rw [← data_matrix A w π]
  have h : (arrange (data A w π)).weight = w := data_weight _ _ _
  exact (congrArg (fun z => Optimal (arrange (data A w π)).matrix z
    ((arrange (data A w π)).decode u)) h).mp b

end

/-! Each run includes the entire column rearrangement before the search. -/
theorem arranged_run (q : Code F (Data F) (Input F)) (p : Flow F (Input F) (Mem Bool))
    (x : Data F) (h : (q.run x).1 = arrange x) {y : Mem Bool} {t : ℕ}
    (u : p.Returns (arrange x) y t) :
    (Flow.seq (.core q) p).Returns x y ((q.run x).2+t) := by
  obtain ⟨l,_,s⟩ := Flow.core_trace q x
  unfold Flow.Returns
  rw [Flow.run,s]
  simp only [mul_zero,add_zero,h]
  exact ⟨⟨trivial,u.1⟩,u.2.1,congrArg (fun v => (q.run x).2+v) u.2.2⟩

end NR53.Paired

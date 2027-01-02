import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import WeightedEdmonds.Model.Syntax

/-!
# Simulating binary field arithmetic with rational arithmetic

The algorithm for the symbolic computation works over the rational
function field of the binary field. The realization in WeightedEdmonds
already implements each operation of that extension over its coefficient
field. Here we compile any program over that coefficient field into the
same instruction set over the rationals.

Represent the two residues by zero and one. Addition and subtraction are
both exclusive-or, computed by subtracting the rational bits and testing
for zero. Only this subtraction can produce a field value outside the two
bits, namely minus one. The compiler and proof include arbitrary nested
arrays, loops, and even the default results for mistyped arguments.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.BinarySimulation
open Cost

abbrev F₂ := ZMod 2

/-- The only three rational scalars needed by the simulation have at
most three bits, counting numerator sign and denominator. -/
structure SmallScalars (H : ℚ → ℕ) : Prop where
  zero : H 0 ≤ 3
  one : H 1 ≤ 3
  negOne : H (-1) ≤ 3

def bit (x : F₂) : ℚ := if x = 0 then 0 else 1

private theorem cases₂ (x : F₂) : x = 0 ∨ x = 1 :=
  (show ∀ y : F₂, y = 0 ∨ y = 1 by decide) x

@[simp] theorem bit_zero : bit 0 = 0 := by simp [bit]
@[simp] theorem bit_one : bit 1 = 1 := by decide
@[simp] theorem bit_eq_zero {x : F₂} : bit x = 0 ↔ x = 0 := by
  simp [bit]

@[simp] theorem bit_mul (x y : F₂) : bit (x * y) = bit x * bit y := by
  rcases cases₂ x with rfl | rfl <;> simp

@[simp] theorem bit_inv (x : F₂) : bit x⁻¹ = (bit x)⁻¹ := by
  rcases cases₂ x with rfl | rfl <;> simp

theorem bit_diff (x y : F₂) :
    bit (x - y) = if bit x - bit y = 0 then 0 else 1 := by
  rcases cases₂ x with rfl | rfl <;> rcases cases₂ y with rfl | rfl <;>
    simp [bit]

variable {H : ℚ → ℕ}

theorem SmallScalars.bit_le (h : SmallScalars H) (x : F₂) : H (bit x) ≤ 3 := by
  unfold bit
  split
  · exact h.zero
  · exact h.one

theorem SmallScalars.diff_le (h : SmallScalars H) (x y : F₂) :
    H (bit x - bit y) ≤ 3 := by
  rcases cases₂ x with rfl | rfl <;> rcases cases₂ y with rfl | rfl <;>
    simp [h.zero, h.one, h.negOne]

/-- Recode the field entries while preserving the structures and indices. -/
def encode : Val F₂ → Val ℚ
  | .nat n => .nat n
  | .int z => .int z
  | .fld x => .fld (bit x)
  | .pair u v => .pair (encode u) (encode v)
  | .vec n f => .vec n fun i => encode (f i)

@[simp] theorem encode_asN (v : Val F₂) : (encode v).asN = v.asN := by cases v <;> rfl
@[simp] theorem encode_asZ (v : Val F₂) : (encode v).asZ = v.asZ := by cases v <;> rfl
@[simp] theorem encode_asK (v : Val F₂) : (encode v).asK = bit v.asK := by
  cases v <;> simp [encode, Val.asK]

@[simp] theorem encode_fst (v : Val F₂) : (encode v).fst = encode v.fst := by
  cases v <;> rfl

@[simp] theorem encode_snd (v : Val F₂) : (encode v).snd = encode v.snd := by
  cases v <;> rfl

@[simp] theorem encode_length (v : Val F₂) : (encode v).length = v.length := by
  cases v <;> rfl

@[simp] theorem encode_get (v : Val F₂) (i : ℕ) :
    (encode v).get i = encode (v.get i) := by
  cases v with
  | vec n f => by_cases h : i < n <;> simp [Val.get, encode, h]
  | _ => rfl

theorem encode_height (h : SmallScalars H) (v : Val F₂) :
    (encode v).height H ≤ max 3 (v.height (fun _ => 0)) := by
  induction v with
  | nat n => exact le_max_right _ _
  | int z => exact le_max_right _ _
  | fld x => exact (h.bit_le x).trans (le_max_left _ _)
  | pair a b ha hb =>
    simp only [encode, Val.height]
    exact max_le (ha.trans (max_le_max le_rfl (le_max_left _ _)))
      (hb.trans (max_le_max le_rfl (le_max_right _ _)))
  | vec n f ih =>
    simp only [encode, Val.height]
    refine max_le ((le_max_left _ _).trans (le_max_right _ _)) (Finset.sup_le ?_)
    intro i hi
    exact (ih i).trans (max_le_max le_rfl ((Finset.le_sup
      (f := fun j => (f j).height (fun _ => 0)) hi).trans (le_max_right _ _)))

/-- The translated program has the same result after decoding, at most
three times the original number of instructions and only a constant
lower threshold for the peak width. -/
structure Simulates (a : Result F₂) (b : Result ℚ) : Prop where
  out : b.out = encode a.out
  time : b.time ≤ 3 * a.time
  peak : b.peak ≤ max 3 a.peak

def normalize : Prog :=
  .cond (.atom .isZero) (.atom .zeroK) (.atom .oneK)

theorem normalize_run (H : ℚ → ℕ) (x : Val ℚ) :
    normalize.run H x =
      ⟨.fld (if x.asK = 0 then 0 else 1), 3,
        max (nb (if x.asK = 0 then 1 else 0)) (H (if x.asK = 0 then 0 else 1))⟩ := by
  by_cases he : x.asK = 0 <;>
    simp [normalize, Prog.run, Prog.branch, Op.apply, Op.steps, Val.flag, Val.asN,
      Val.height, he]

theorem normalize_peak (h : SmallScalars H) (x : Val ℚ) :
    (normalize.run H x).peak ≤ 3 := by
  rw [normalize_run]
  by_cases he : x.asK = 0
  · simp only [if_pos he]
    exact max_le (by decide) h.zero
  · simp only [if_neg he]
    exact max_le (by decide) h.one

def compileOp : Op → Prog
  | .negK => normalize
  | .addK | .subK => .seq (.atom .subK) normalize
  | o => .atom o

def compile : Prog → Prog
  | .atom o => compileOp o
  | .seq p q => .seq (compile p) (compile q)
  | .pair p q => .pair (compile p) (compile q)
  | .cond t p q => .cond (compile t) (compile p) (compile q)
  | .tab q p => .tab (compile q) (compile p)
  | .loop q a p => .loop (compile q) (compile a) (compile p)

private theorem unchanged (h : SmallScalars H) (o : Op) (x : Val F₂)
    (he : o.apply (encode x) = encode (o.apply x)) :
    Simulates ((Prog.atom o).run (fun _ => 0) x) ((Prog.atom o).run H (encode x)) := by
  refine ⟨he, ?_, ?_⟩
  · change o.steps ≤ 3 * o.steps
    omega
  · simp only [Prog.run, he]
    exact encode_height h _

private theorem difference (h : SmallScalars H) (x : Val F₂) :
    Simulates ((Prog.atom .subK).run (fun _ => 0) x)
      ((Prog.seq (.atom .subK) normalize).run H (encode x)) := by
  let y : Val ℚ := .fld (bit x.fst.asK - bit x.snd.asK)
  have he : Op.subK.apply (encode x) = y := by simp [Op.apply, y]
  change Simulates ⟨.fld (x.fst.asK - x.snd.asK), 3, 0⟩
    (Prog.series ⟨Op.subK.apply (encode x), 3, (Op.subK.apply (encode x)).height H⟩
      (normalize.run H (Op.subK.apply (encode x))))
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prog.series, normalize_run, y, Val.asK, encode, bit_diff]
  · rw [normalize_run]
    exact (show 3 + 3 ≤ 3 * 3 by decide)
  · exact (max_le (h.diff_le _ _) (normalize_peak h y)).trans (le_max_left _ _)

theorem compileOp_simulates (h : SmallScalars H) (o : Op) (x : Val F₂) :
    Simulates ((Prog.atom o).run (fun _ => 0) x) ((compileOp o).run H (encode x)) := by
  cases o
  case negK =>
    change Simulates ⟨.fld (-x.asK), 1, 0⟩ (normalize.run H (encode x))
    refine ⟨?_, ?_, (normalize_peak h _).trans (le_max_left _ _)⟩
    · simp [normalize_run, encode, ZMod.neg_eq_self_mod_two, bit]
    · rw [normalize_run]
      exact le_rfl
  case subK => exact difference h x
  case addK =>
    have he : ((Prog.atom .addK).run (fun _ => 0) x) =
        ((Prog.atom .subK).run (fun _ => 0) x) := by
      simp [Prog.run, Op.apply, Op.steps, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    rw [he]
    exact difference h x
  all_goals
    apply unchanged h
    simp [Op.apply, encode, Val.flag]

namespace Simulates

variable {a b q : Result F₂} {r s t : Result ℚ}

theorem index (ha : Simulates a r) : r.out.asN = a.out.asN := by
  rw [ha.out, encode_asN]

private theorem combine (ha : Simulates a r) (hb : Simulates b s) (c : ℕ) :
    Simulates ⟨b.out, a.time + b.time + c, max a.peak b.peak⟩
      ⟨s.out, r.time + s.time + c, max r.peak s.peak⟩ := by
  refine ⟨hb.out, ?_, ?_⟩
  · have := ha.time
    have := hb.time
    dsimp only
    omega
  · have := ha.peak
    have := hb.peak
    dsimp only
    omega

theorem series (ha : Simulates a r) (hb : Simulates b s) :
    Simulates (Prog.series a b) (Prog.series r s) :=
  ha.combine hb 0

theorem pair (ha : Simulates a r) (hb : Simulates b s) :
    Simulates (Prog.both a b) (Prog.both r s) := by
  have hc := ha.combine hb 2
  exact ⟨congrArg₂ Val.pair ha.out hb.out, hc.time, hc.peak⟩

theorem branch (hq : Simulates q t) (ha : Simulates a r) (hb : Simulates b s) :
    Simulates (Prog.branch q a b) (Prog.branch t r s) := by
  simp only [Prog.branch, hq.index]
  split
  · exact hq.combine hb 1
  · exact hq.combine ha 1

theorem table (hq : Simulates q t) (f : ℕ → Result F₂) (g : ℕ → Result ℚ)
    (h : ∀ i, Simulates (f i) (g i)) :
    Simulates (Prog.table q (fun i => f i.val)) (Prog.table t (fun i => g i.val)) := by
  rw [Prog.table, Prog.table, hq.index]
  constructor
  · exact congrArg (Val.vec _) (funext fun i => (h i.val).out)
  · have hs : (∑ i : Fin q.out.asN, ((g i.val).time + 6)) ≤
        3 * ∑ i : Fin q.out.asN, ((f i.val).time + 6) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by have := (h i.val).time; omega
    have := hq.time
    dsimp only
    omega
  · have hs : (Finset.univ.sup fun i : Fin q.out.asN => (g i.val).peak) ≤
        max 3 (Finset.univ.sup fun i : Fin q.out.asN => (f i.val).peak) := by
      refine Finset.sup_le fun i hi => (h i.val).peak.trans (max_le_max le_rfl ?_)
      exact Finset.le_sup (f := fun j : Fin q.out.asN => (f j.val).peak) hi
    have := hq.peak
    dsimp only
    omega

theorem count (hq : Simulates q t) (ha : Simulates a r)
    (f : Val F₂ → Result F₂) (g : Val ℚ → Result ℚ)
    (h : ∀ y, Simulates (f y) (g (encode y))) (x : Val F₂) (i : ℕ) :
    Simulates (Prog.count q a f x i) (Prog.count t r g (encode x) i) := by
  induction i with
  | zero =>
    refine ⟨ha.out, (hq.combine ha 4).time, ?_⟩
    have := hq.peak
    have := ha.peak
    simp only [Prog.count, hq.index]
    omega
  | succ i ih =>
    let y := Val.pair x (.pair (.nat i) (Prog.count q a f x i).out)
    rw [Prog.count, Prog.count]
    simp only [ih.out]
    exact ih.combine (h y) 8

end Simulates

/-- Arbitrary programs are translated compositionally. The bounds hold
for the same run, including every iteration of every counted loop. -/
theorem compile_simulates (h : SmallScalars H) (p : Prog) (x : Val F₂) :
    Simulates (p.run (fun _ => 0) x) ((compile p).run H (encode x)) := by
  induction p generalizing x with
  | atom o => exact compileOp_simulates h o x
  | seq p q ih jh =>
    simp only [compile, Prog.run, (ih x).out]
    exact (ih x).series (jh _)
  | pair p q ih jh => exact (ih x).pair (jh x)
  | cond p q r ih jh kh => exact (ih x).branch (jh x) (kh x)
  | tab q p ih jh =>
    exact (ih x).table
      (fun i => p.run (fun _ => 0) (.pair x (.nat i)))
      (fun i => (compile p).run H (.pair (encode x) (.nat i)))
      (fun i => jh (.pair x (.nat i)))
  | loop q a p ih jh kh =>
    simp only [compile, Prog.run, (ih x).index]
    exact (ih x).count (jh x) (p.run (fun _ => 0)) ((compile p).run H) kh x _

end SEDC.BinarySimulation
end

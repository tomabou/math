import WLMI.Pairs.Radix
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.NumberTheory.Bertrand
import WLMI.Language.Toll
import WLMI.Trials.BorderRate

/-!
# A deterministic source of independent binary coefficients

If one input element has a long Frobenius orbit, powers of that same
element suffice. Otherwise every entry belongs to one common finite
subfield whose degree divides l!. The factorial appears only in proofs.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Scalar
open WLMI.Flag Matrix Function Finset
variable {K : Type} [Field K] {l p d : ℕ}

theorem room (K : Type) [Field K] [CharP K p] (h : 2^l ≤ p) : Room K l := by
  intro i j hi hj he
  have hm : i % p = j % p := (CharP.natCast_eq_natCast K p).mp he
  rwa [Nat.mod_eq_of_lt (hi.trans_le h),Nat.mod_eq_of_lt (hj.trans_le h)] at hm

def rich (p l : ℕ) (x : K) := ∀ i : Fin l, x^(p^(i.val+1)) ≠ x

def basis (x : K) (l : ℕ) : Alphabet K l := fun i => x^i.val

variable [Fact p.Prime] [CharP K p] {x : K}

theorem orbit_order (hx : rich p l x) {i j : Fin l}
    (he : x^(p^i.val) = x^(p^j.val)) : i.val ≤ j.val := by
  by_contra! h
  let k : Fin l := ⟨i.val-j.val-1,by omega⟩
  apply hx k
  apply (iterateFrobenius K p j.val).injective
  rw [iterateFrobenius_def,iterateFrobenius_def,← pow_mul,← pow_add]
  have hh : k.val+1+j.val=i.val := by unfold k; dsimp; omega
  rw [hh]; exact he

def bits (K : Type) [Field K] (v : Word l) : Fin l → K :=
  fun i => if v i then 1 else 0

theorem vandermonde_eq (p : ℕ) [Fact p.Prime] [CharP K p] (v : Word l) :
    (vandermonde (fun i : Fin l => x^(p^i.val))).mulVec (bits K v) =
      fun i => iterateFrobenius K p i.val (letter (basis x l) v) := by
  funext i
  have hp : p ^ i.val ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
  simp [zero_pow hp,letter,sumRange_eq,basis,Matrix.mulVec,dotProduct,bits,mul_ite,
    map_sum,apply_ite (iterateFrobenius K p i.val),map_pow,iterateFrobenius_def]

theorem rich.distinct (hx : rich p l x) : Distinct (basis x l) := by
  have hi : Injective (fun i : Fin l => x^(p^i.val)) :=
    fun _ _ he => Fin.ext (le_antisymm (orbit_order hx he) (orbit_order hx he.symm))
  have hm := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hi)))
  intro u v hv
  have hb : bits K u = bits K v := hm (by rw [vandermonde_eq,vandermonde_eq,hv])
  funext i
  have he := congrFun hb i
  cases hu : u i <;> cases hw : v i <;> simp [bits,hu,hw] at he ⊢

def ground (K : Type) [Field K] (p l : ℕ) [Fact p.Prime] [CharP K p] : Subfield K :=
  (iterateFrobenius K p l.factorial).eqLocusField (RingHom.id K)

theorem mem_ground : x ∈ ground K p l ↔ x^(p^l.factorial) = x := by
  rw [ground,RingHom.mem_eqLocusField,iterateFrobenius_def,RingHom.id_apply]

theorem short (h : ¬rich p l x) : x ∈ ground K p l := by
  unfold rich at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  apply mem_ground.mpr
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (Nat.succ_pos i.val) i.isLt
  rw [hm,pow_mul]
  clear hm
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,pow_mul,ih,hi]

open Polynomial in
instance ground_finite (K : Type) [Field K] (p l : ℕ) [Fact p.Prime] [CharP K p] :
    Finite (ground K p l) := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hf := Polynomial.finite_setOfPred_isRoot
    (FiniteField.X_pow_card_pow_sub_X_ne_zero (K':=K) (Nat.factorial_ne_zero l) hp)
  refine Set.Finite.to_subtype (hf.subset ?_)
  intro x hx
  simpa [Polynomial.IsRoot,sub_eq_zero] using (mem_ground.mp hx)

theorem rank_dvd (K : Type) [Field K] (p l : ℕ) [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) (ground K p l)] :
    Module.finrank (ZMod p) (ground K p l) ∣ l.factorial := by
  let T := ground K p l
  rw [← FiniteField.orderOf_frobeniusAlgHom]
  apply orderOf_dvd_of_pow_eq_one
  have hh (s : ℕ) (y : T) : ((FiniteField.frobeniusAlgHom (ZMod p) T)^s) y = y^(p^s) := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ',AlgHom.mul_apply,ih,FiniteField.coe_frobeniusAlgHom,
        ZMod.card,pow_succ,pow_mul]
  apply AlgHom.ext; intro y
  change ((FiniteField.frobeniusAlgHom (ZMod p) T)^l.factorial) y = y
  rw [hh]
  apply Subtype.ext
  exact mem_ground.mp y.property

end WLMI.Scalar
end

/-! # Extension scalars represented by fixed arrays of base-field elements -/
noncomputable section
namespace WLMI.Scalar
open Matrix Finset
variable {T E : Type} [Field T] [Field E] [Algebra T E] {p d l : ℕ}
  (b : Module.Basis (Fin d) T E)

/-- A type alias keeps the extension multiplication separate from
pointwise multiplication. Its elements are exactly d scalar cells. -/
def FieldVec (_b : Module.Basis (Fin d) T E) := Fin d → T
abbrev Raw (T : Type) (d : ℕ) := Fin d → T

def store (b : Module.Basis (Fin d) T E) : Raw T d → FieldVec b := fun u => u
def load {b : Module.Basis (Fin d) T E} : FieldVec b → Raw T d := fun x => x

@[simp] theorem load_store (u : Raw T d) : load (store b u) = u := rfl
@[simp] theorem store_load (x : FieldVec b) : store b (load x) = x := rfl

def decode : FieldVec b ≃ E := b.equivFun.symm.toEquiv

instance fieldVecField : Field (FieldVec b) := (decode b).field
instance fieldVecDec [DecidableEq T] : DecidableEq (FieldVec b) :=
  inferInstanceAs (DecidableEq (Fin d → T))

def restore : FieldVec b ≃+* E := (decode b).ringEquiv
def inclusion : T →+* FieldVec b := (restore b).symm.toRingHom.comp (algebraMap T E)

variable {b} (x y : FieldVec b)

theorem load_inj : Function.Injective (@load T E _ _ _ d b) := fun _ _ h => h
theorem load_def : load x = b.equivFun (restore b x) :=
  (b.equivFun.apply_symm_apply _).symm

@[simp] theorem read_zero : load (0 : FieldVec b) = 0 := by rw [load_def,map_zero,map_zero]
@[simp] theorem read_one : load (1 : FieldVec b) = b.equivFun 1 := by rw [load_def,map_one]
@[simp] theorem read_add : load (x+y) = load x+load y := by
  rw [load_def,load_def x,load_def y,map_add,map_add]
@[simp] theorem read_sub : load (x-y) = load x-load y := by
  rw [load_def,load_def x,load_def y,map_sub,map_sub]

theorem read_inclusion (r : T) :
    load (inclusion b r) = fun i => r*b.equivFun 1 i := by
  have hh : restore b (inclusion b r) = algebraMap T E r := (restore b).apply_symm_apply _
  rw [load_def,hh,Algebra.algebraMap_eq_smul_one,map_smul]; rfl

def single (b : Module.Basis (Fin d) T E) (i : Fin d) :=
  store b (fun j => if j = i then 1 else 0)

theorem expand : restore b x = ∑ i, load x i • b i := b.equivFun_symm_apply _
theorem restore_single (j : Fin d) : restore b (single b j) = b j := by
  rw [expand]; simp [single]

def action (x : FieldVec b) : Gauss.Sq T d :=
  Matrix.of fun i j => load (x*single b j) i

theorem action_vec : (action x).mulVec (load y) = load (x*y) := by
  rw [load_def (x*y),map_mul,expand y,Finset.mul_sum,map_sum]
  ext i
  simp only [mulVec,dotProduct,action,of_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [load_def (x*_),map_mul,restore_single,mul_smul_comm,map_smul,Pi.smul_apply,smul_eq_mul,
    mul_comm]

theorem act_inv : ((action x)⁻¹).mulVec (load (1 : FieldVec b)) = load (x⁻¹) := by
  by_cases hx : x=0
  · subst x
    have hz : action (0 : FieldVec b) = 0 := by ext; simp [action]
    simp [hz]
  · have hm : action (x⁻¹) * action x = 1 := by
      ext i j
      have hh := action_vec (x⁻¹) (x * single b j)
      rw [inv_mul_cancel_left₀ hx] at hh
      simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.one_apply,action,single] using
        congrFun hh i
    have ht := action_vec (x⁻¹) (1 : FieldVec b)
    rw [Matrix.inv_eq_left_inv hm]
    simpa using ht

def letters (b : Module.Basis (Fin d) T E) (hl : l ≤ d) : WLMI.Flag.Alphabet (FieldVec b) l :=
  fun i => single b (Fin.castLE hl i)

theorem unique (hl : l ≤ d) : WLMI.Flag.Distinct (letters b hl) := by
  have hh (v : WLMI.Flag.Word l) (i : Fin l) :
      load (WLMI.Flag.letter (letters b hl) v) (Fin.castLE hl i) =
      if v i then 1 else 0 := by
    rw [WLMI.Flag.letter,sumRange_eq,load_def,map_sum,map_sum,Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · rw [← load_def]
      split <;> simp [letters,single]
    · intro k _ hk
      rw [← load_def]
      split <;> simp [letters,single,hk.symm]
    · simp
  intro u v he
  funext i
  have ht := hh u i
  rw [he,hh v] at ht
  cases hu : u i <;> cases hv : v i <;> simp [hu,hv] at ht ⊢

end WLMI.Scalar
end

/-! # Programs for the seven field operations and the input conversion -/
noncomputable section
namespace WLMI.Scalar
open Model Model.Build Gauss
variable {T E X : Type} [Field T] [Field E] [Algebra T E] [DecidableEq T]
  {p d l t : ℕ} {b : Module.Basis (Fin d) T E}

def zeroGate : Build T (fun _ : X => (0 : FieldVec b)) (10*(d+1)) := by
  apply limit
  · apply Build.equal (f:=fun _ : X => fun _ : Fin d => (0:T))
    · exact table (atom .kzero)
    · intro _; exact (read_zero (b:=b)).symm
  · omega

def addGate : Build T (fun x : FieldVec b × FieldVec b => x.1+x.2) (1+d*40) := by
  apply Build.equal (f:=fun x : Raw T d × Raw T d => x.1+x.2) Delay.vplus
  intro x; exact (read_add (b:=b) x.1 x.2).symm

def subGate : Build T (fun x : FieldVec b × FieldVec b => x.1-x.2) (1+d*40) := by
  apply limit
  · apply Build.equal (f:=fun x : Raw T d × Raw T d => x.1-x.2)
    · apply table; simp only [Pi.sub_apply]; scalar
    · intro x; exact (read_sub (b:=b) x.1 x.2).symm
  · ring_nf; omega

def testGate : Build T (fun x : FieldVec b => decide (x=0)) (10+d*50) := by
  apply limit
  · apply Build.equal (f:=fun x : Raw T d => Reduce.every fun i => decide (x i = 0))
    · apply Reduce.everyCode; exact isZero (Build.read (atom .fst) (atom .snd))
    · intro x
      apply Bool.eq_iff_iff.mpr
      simp only [Reduce.every_true,decide_eq_true_eq]
      change (∀ i, x i = 0) ↔ store b x = 0
      rw [← (load_inj (b:=b)).eq_iff,read_zero,load_store]
      exact funext_iff.symm
  · omega

end WLMI.Scalar
end

/-! # A polylogarithmic implementation of an extension with a large alphabet -/
noncomputable section
namespace WLMI.Scalar
open Model Rapid LV WLMI.Flag

def price (Q : MM.Square) := 2000000+20000*MM.sqFactor Q
def rate (Q : MM.Square) (l : ℕ) := price Q*(l+1)^7

variable {T E : Type} [Field T] [Field E] [Algebra T E] [DecidableEq T]
  {p d l t : ℕ} {b : Module.Basis (Fin d) T E}

theorem block (hd : 0 < d) (hh : d ≤ 2*l) : Rapid.small d d ≤ 80*(l+1)^7 := by
  have hl : logR d ≤ 2*d :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (Nat.lt_two_pow_self (n:=2*d)).le
  have hr : MM.root d ≤ 2*d := by unfold MM.root; have := Nat.sqrt_le_self d; omega
  calc
    _ ≤ (2*l)*(2*l)*(4*l)*(4*l+1) := by unfold Rapid.small; gcongr <;> omega
    _ ≤ _ := by ring_nf; omega

theorem allowance (Q : MM.Square) (hd : 0 < d) (hh : d ≤ 2*l) :
    2000*(d+1)^6*(l+1)+Rapid.reduction Q d ≤ rate Q l := by
  have ht := (Rapid.reduction_le Q hd le_rfl).trans (Nat.mul_le_mul_left _ (block hd hh))
  have hs : 2000*(d+1)^6*(l+1) ≤ 2000*(2*l+1)^6*(l+1) := by gcongr
  unfold rate price
  linarith only [ht,hs,Nat.zero_le (MM.sqFactor Q*(l+1)^7),
    Nat.zero_le (l^7),Nat.zero_le (l^6),Nat.zero_le (l^5),Nat.zero_le (l^4),
    Nat.zero_le (l^3),Nat.zero_le (l^2),Nat.zero_le l]

end WLMI.Scalar
end

/-! # Finding an alphabet directly among the input entries -/
noncomputable section
namespace WLMI.Scalar
open Model Model.Build WLMI.Flag
variable {K X : Type} [Field K] [DecidableEq K] {p l r n t : ℕ}

omit [DecidableEq K] in
theorem advance (x y : K) (i : Fin l) :
    produce (fun z => (z,z*x)) l y i = y*x^i.val := by
  induction l generalizing y with
  | zero => exact i.elim0
  | succ l ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [produce]
    · simp [produce,ih,pow_succ',mul_assoc]

def basisCode (l : ℕ) : Build K (fun x : K => basis x l) (10+20*l) := by
  apply Build.limit
  · apply (Build.emit (K:=K) (X:=K) (g:=fun x y => (y,y*x)) l (atom .kone)
      (pair (atom .snd) (kmul (atom .snd) (atom .fst)))).equal
    intro x
    funext i
    simp [advance,basis]
  · omega

end WLMI.Scalar
end

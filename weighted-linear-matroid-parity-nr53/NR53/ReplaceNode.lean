import NR53.ReplaceProgram
import NR53.ReplaceRule
import NR53.SpinNormal
import NR53.HeavySelect
import NR53.SpinColumn

/-! P.15. A single program for a list of replacements. Addresses are not required to be distinct and targets need no promises outside the given rectangle. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Replace
open Matrix Finset Elim

section
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}

abbrev Packet (F : Type) := ℕ × Settings × Grid F
variable [DecidableEq F]

def rows (x : Packet F) := rectangle x.1 x.2.1.1 x.2.2

def solve (old : Bool) (x : Packet F) :=
  run old (rule old x.2.1) (2*x.2.1.1) (Nat.clog 2 x.1) 0 (rows x)

def Output (old : Bool) (x : Packet F) (u : Report F) :=
  Answers old (rule old x.2.1) (rows x) x.1 u

theorem output_ok (old : Bool) (x : Packet F) : Output old x (solve old x) := by
  have p : ∀ u : Packet F, ∀ j, Pad u.2.1.1 (rows u j) := by
    intro u j k h
    by_cases e : j<u.1 <;> simp [rows,rectangle,tab,e,Nat.not_lt.mpr h]
  exact Table.exact_at (menu F old (fun u : Packet F => u.2.1))
    Prod.fst rows (fun i => pad_rule old i.2.1) p x

theorem paid (old : Bool) {s : ℝ} (P : ProductSpec F s (fun n b => b ≤ n))
    (hs : 2 < s) (x : I → Packet F) (pos : ∀ i, 0 < (x i).1)
    (small : ∀ i, (x i).1 ≤ (x i).2.1.1) :
    Paid F x (fun i => solve old (x i)) (fun i => WideChoice.tariff s (x i).1 (x i).2.1.1) := by
  let A := menu F old (fun i => (x i).2.1)
  let n := fun i => (x i).1
  have h : Dense F s n A.t := ⟨P,hs,pos,small⟩
  have y := Paid.input (F:=F) (a:=x) (T:=WideChoice.invoice s n A.t)
  have v := Fixed.var (F:=F) (X:=Packet F)
  have w := Fixed.var (F:=F) (X:=(Packet F × ℕ) × ℕ)
  have z := v.fst.payRect v.snd.fst.fst
    ((w.fst.fst.snd.snd.get w.fst.snd).get w.snd) x h.limit
    (fun i => WideChoice.panel (pos i) (small i) hs.le)
  exact (y.fst.pair (y.snd.fst.fst.pair (y.snd.fst.pair z))).seq
    (Table.paid (fun i => rows (x i)) h
      (paid_rule _ (fun i => (pos i).trans_le (small i)) old))

end

/-! Each stored displacement acts on covectors by precomposition with a shear or with its inverse. -/
section
variable {F : Type} [Field F] {X : Type} {J : Type} [Fintype J] [DecidableEq J] {n t i b d : ℕ}
open Skew Wedge Wedge.Spin
variable {e : J ≃ Fin t} {L M : (J → F) ≃ₗ[F] (J → F)} {x : Mem F} {a k : J}

section

def read (e : J ≃ Fin t) (x : Mem F) : J → F := fun i => x (e i).val

def Realizes (e : J ≃ Fin t) (A : Endo F) (L : (J → F) ≃ₗ[F] (J → F)) :=
  ∀ z i, read e (A z) i = read e z ⬝ᵥ L (axis F i)

theorem Realizes.id (e : J ≃ Fin t) :
    Realizes e (LinearMap.id : Endo F) (LinearEquiv.refl F (J → F)) := by
  intro z i
  exact (dot_axis _ i).symm

theorem Realizes.then_apply {A : Endo F} (h : Realizes e A L) (z : Mem F) (v : J → F) :
    read e (A z) ⬝ᵥ v = read e z ⬝ᵥ L v := by
  let g := (dotProductEquiv F J (read e z)).comp L.toLinearMap
  have l : read e (A z) = fun i => g (axis F i) := funext (h z)
  rw [l,dot_form]
  rfl

theorem Realizes.product {A B : Endo F} (h : Realizes e A L) (g : Realizes e B M) :
    Realizes e (B.comp A) (M.trans L) := by
  intro z i
  rw [LinearMap.comp_apply,g (A z),h.then_apply,LinearEquiv.trans_apply]

omit [Fintype J] in
theorem unit_at (F : Type) [Field F] (e : J ≃ Fin t) (a i : J) :
    unit F (e a).val (e i).val = axis F i a := by
  by_cases h : i = a
  · subst i
    simp [axis,unit]
  · have l : (e i).val ≠ (e a).val := fun m => h (e.injective (Fin.ext m))
    simp [axis,unit,l,Ne.symm h]

theorem chip_at (r : Change F) (z : Mem F) (j : ℕ) :
    chip r z j = z j + z r.1 * r.2 j := rfl

theorem old_unit (q : Mem Directive) (h : (q i).1 = (e a).val)
    (m : read e x a = 1) :
    Realizes e (chip (oldRule (t,q) i x)) (shear a (read e x) m) := by
  intro z j
  change chip _ _ _ = _
  rw [chip_at,shear_apply,rebase_axis,dotProduct_add,dot_axis,dotProduct_smul,dot_axis]
  simp only [oldRule,tab_in _ _ (e j).isLt,h,unit_at,offset,read,smul_eq_mul,mul_comm]

end

/-! Recover the compatible pivot and the full half-open column from a nonzero common multiple. All tie preferences are part of the input. -/
section
variable [DecidableEq F] {p s q u : J → ℤ} {l : ℤ} {c : Directive}

section

structure Fit (e : J ≃ Fin t) (c : Directive) (x : Mem F)
    (M : (J → F) ≃ₗ[F] (J → F)) (p s q u : J → ℤ) (k : J) (l : ℤ) : Prop where
  flag : Flag M p s q u
  sum : ∑ j, p j = ∑ j, q j
  pos : 0 < l
  price : ∀ j, M (axis F j) k ≠ 0 → c.2.1 (e j).val = p j
  goal : c.2.2.1 = q k
  time : c.2.2.2.1 = l
  column : ∃ d : F, d ≠ 0 ∧ ∀ j, x (e j).val = d * M (axis F j) k

def fav (e : J ≃ Fin t) (c : Directive) (a : J) := c.2.2.2.2 (e a).val = true

namespace Fit
variable (h : Fit e c x M p s q u k l)
include h

theorem test (j : J) :
    eligible c x (e j).val ↔ PivotAt M p s q u j k l := by
  obtain ⟨d,ne,col⟩ := h.column
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not,h.goal,col,mul_eq_zero,ne,false_or]
  exact ⟨fun v => ⟨h.flag,(h.price j v.2).symm.trans v.1,v.2,h.pos⟩,
    fun v => ⟨(h.price j v.coeff).trans v.price,v.coeff⟩⟩

theorem selected (bids : Mem ℤ) :
    ∃ a, vote t c bids x = (e a).val ∧ PivotAt M p s q u a k l ∧
      (∀ j, PivotAt M p s q u j k l → grade t c bids (e j).val ≤ grade t c bids (e a).val) := by
  obtain ⟨j,r,_⟩ := h.flag.choose h.sum k h.pos (fav e c)
  have b : vote t c bids x < t := (largest_bound _ _ _).elim id
    (fun w => w.trans_lt ((Nat.zero_le (e j).val).trans_lt (e j).isLt))
  obtain ⟨a,v⟩ := e.surjective ⟨vote t c bids x,b⟩
  have w : (e a).val = vote t c bids x := congrArg Fin.val v
  have g (i : J) (y : PivotAt M p s q u i k l) :
      eligible c x (e a).val ∧ grade t c bids (e i).val ≤ grade t c bids (e a).val := by
    rw [w]
    exact largest_spec _ _ _ _ (e i).isLt ((h.test i).mpr y)
  exact ⟨a,w.symm,(h.test a).mp (g j r).1,fun i y => (g i y).2⟩

omit [DecidableEq F] in
theorem exact_column (r : PivotAt M p s q u a k l) (j : J) :
    ratio c x (e a).val (e j).val = PivotAt.rho M p a k l j := by
  obtain ⟨d,ne,col⟩ := h.column
  by_cases v : M (axis F j) k = 0
  · simp [ratio,col,v,PivotAt.rho]
  · simp [ratio,window,h.price j v,h.price a r.coeff,h.time,col,ne,PivotAt.rho,mul_div_mul_left]

theorem inverse {B : Grid ℤ} (r : PivotAt M p s q u a k l) (m : Mem Directive)
    (z : m i = c) (b : vote t c (B i) x = (e a).val) :
    Realizes e (chip (ballot (t,m) B i x)) r.pivotMap.symm := by
  intro y j
  change chip _ _ _ = _
  rw [chip_at,PivotAt.pivotMap,shear_symm,dotProduct_sub,dot_axis,dotProduct_smul,dot_axis]
  simp only [ballot,z,b,tab_in _ _ (e j).isLt,h.exact_column r,unit_at,offset,read,smul_eq_mul]
  ring

end Fit

end

/-! The observed columns from the paid run are precisely the columns consumed by P.15 and P.14. Any nonzero scale in the odd kernel is allowed. -/
section
variable {m : Mem Directive} {V : Grid F} {w : Report F}

omit [DecidableEq F] in
theorem previous (run : Answers true (oldRule (F:=F) (t,m)) V n w)
    (hi : i<n) (h : Realizes e (seq true (oldRule (t,m)) V i) L)
    (b : (m i).1 = (e a).val) (r : read e (V i) a = 1) :
    let N := L.trans (shear a (read e (V i)) r)
    Realizes e (seq true (oldRule (t,m)) V (i+1)) N ∧
    ∀ j, read e (w.2.2 i) j = oldCol N a (axis F j) := by
  refine ⟨?_,?_⟩
  · rw [seq]
    exact (old_unit m b r).product h
  · intro j
    rw [(run _ hi).2,h]
    exact (rebase_same a (read e (V i)) (L (axis F j))).symm

variable {bids : Grid ℤ}

theorem changed_input (h : Realizes e (seq false (ballot (t,m) bids) V i) L.symm)
    (z : ∃ d : F, d ≠ 0 ∧ ∀ j, V i (e j).val = d * M (L (axis F j)) k) :
    ∃ d : F, d ≠ 0 ∧ ∀ j, seq false (ballot (t,m) bids) V i (V i) (e j).val =
      d * M (axis F j) k := by
  obtain ⟨d,ne,b⟩ := z
  have w : read e (V i) = d • (fun j => oldCol (L.trans M) k (axis F j)) := funext b
  refine ⟨d,ne,fun j => ?_⟩
  change read e _ j = _
  rw [h,w,smul_dotProduct,dot_form]
  simp [oldCol,LinearEquiv.trans_apply,coord]

theorem updated (run : Answers false (ballot (F:=F) (t,m) bids) V n w)
    (hi : i<n) (h : Realizes e (seq false (ballot (t,m) bids) V i) L.symm)
    {B : Ext F (J → F) ≃ₗ[F] Ext F (J → F)} (b : Spin B) (d : vac (B 1) ≠ 0)
    (f : Filters B p s q u) (sum : ∑ j, p j = ∑ j, q j)
    (odd : ∀ j, u j % 2 = 1) (pos : 0 < l)
    (prices : ∀ j, mat B (axis F j) k ≠ 0 → (m i).2.1 (e j).val = p j)
    (goal : (m i).2.2.1 = q k) (time : (m i).2.2.2.1 = l)
    (z : ∃ r : F, r ≠ 0 ∧ ∀ j, V i (e j).val = r * mat B (L (axis F j)) k) :
    ∃ (a : J) (r : PivotAt (middle b d) p s q u a k l)
      (R : Ext F (J → F) ≃ₗ[F] Ext F (J → F)),
      Normal B p s q u a k l (PivotAt.rho (middle b d) p a k l) R ∧
      (∀ j, PivotAt (middle b d) p s q u j k l →
        grade t (m i) (bids i) (e j).val ≤ grade t (m i) (bids i) (e a).val) ∧
      (w.1 i).1 = (e a).val ∧
      (∀ j, (w.1 i).2 (e j).val = axis F j a - PivotAt.rho (middle b d) p a k l j) ∧
      Realizes e (seq false (ballot (t,m) bids) V (i+1)) (L.trans r.pivotMap).symm := by
  let y := seq false (ballot (t,m) bids) V i (V i)
  have fit : Fit e (m i) y (middle b d) p s q u k l :=
    ⟨f.transfer,sum,pos,prices,goal,time,changed_input h (M:=middle b d) z⟩
  obtain ⟨a,r,c,k'⟩ := fit.selected (bids i)
  obtain ⟨R,g⟩ := isolate b d f sum odd c
  refine ⟨a,c,R,g,k',?_,?_,?_⟩
  · rw [(run _ hi).1]
    exact r
  · intro j
    rw [(run _ hi).1]
    change (ballot (t,m) bids i y).2 _ = _
    simp only [ballot,r,tab_in _ _ (e j).isLt,fit.exact_column c,unit_at]
  · rw [seq]
    exact h.product (fit.inverse c m rfl r)

end

end

end

end NR53.Replace

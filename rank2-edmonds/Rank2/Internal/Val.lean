import Rank2.Internal.CapProof
import Rank2.Arrays
import Rank2.OnlinePrime.Number

/-! Pure-value semantics for fixed-size fragments. Size independence
is used only after the input and output types have been fixed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Code Run
variable {A B D : Wire} {I J K : Type} [Field K] [DecidableEq K]

@[simp] theorem val_arg (x : A K) : val (.arg : Code A A) x = x := rfl
@[simp] theorem val_fst (x : Both A B K) : val (.fst : Code (Both A B) A) x = x.1 := rfl
@[simp] theorem val_snd (x : Both A B K) : val (.snd : Code (Both A B) B) x = x.2 := rfl
@[simp] theorem val_seq (p : Code A B) (q : Code B D) (x : A K) :
    val (.seq p q) x = val q (val p x) := rfl
@[simp] theorem val_keep (p : Code A B) (q : Code (Both A B) D) (x : A K) :
    val (.keep p q) x = val q (x,val p x) := rfl
@[simp] theorem val_pair (p : Code A B) (q : Code A D) (x : A K) :
    val (.pair p q) x = (val p x,val q x) := rfl

@[simp] theorem val_flag (a : Bool) (x : A K) : val (.flag a) x = a := rfl
@[simp] theorem val_false (x : A K) : val (.lit false) x = (0 : K) := rfl
@[simp] theorem val_true (x : A K) : val (.lit true) x = (1 : K) := rfl
@[simp] theorem val_lit (a : Bool) (x : A K) : val (.lit a) x = if a then (1:K) else 0 := rfl
@[simp] theorem val_add (p q : Code A Scalar) (x : A K) :
    val (.add p q) x = val p x + val q x := rfl
@[simp] theorem val_sub (p q : Code A Scalar) (x : A K) :
    val (.sub p q) x = val p x - val q x := rfl
@[simp] theorem val_mul (p q : Code A Scalar) (x : A K) :
    val (.mul p q) x = val p x * val q x := rfl
@[simp] theorem val_divide (p q : Code A Scalar) (x : A K) :
    val (.divide p q) x = val p x / val q x := by
  change (if val q x = 0 then (0 : K) else val p x / val q x) = _
  split <;> simp_all

@[simp] theorem val_isZero (p : Code A Scalar) (x : A K) :
    val (.isZero p) x = decide (val p x = 0) := rfl

@[simp] theorem val_cond (p : Code A Flag) (q r : Code A B) (x : A K) :
    val (.cond p q r) x = if val p x then val q x else val r x := by
  simp only [val,run,bind_val]; split <;> simp_all

@[simp] theorem val_number (n : ℕ) (x : A K) :
    val (.number n) x = n := rfl
@[simp] theorem val_toNat {n : ℕ} (p : Code A (Addr (Fin n))) (x : A K) :
    val (.toNat p) x = (val p x).val := rfl
@[simp] theorem val_le (p q : Code A Index) (x : A K) :
    val (.le p q) x = decide (val p x ≤ val q x) := rfl

variable [Fintype I] [Fintype J]
@[simp] theorem val_addr (i : I) (x : A K) :
    val (.addr i) x = i := rfl
omit [Fintype I] in
@[simp] theorem val_read (p : Code A (Table I B)) (q : Code A (Addr I)) (x : A K) :
    val (.read p q) x = val p x (val q x) := rfl
@[simp] theorem val_atIdx (p : Code A (Table I B)) (i : I) (x : A K) :
    val (.atIdx p i) x = val p x i := rfl
@[simp] theorem val_tab (f : I → Code A B) (x : A K) :
    val (.tab f) x = fun i => val (f i) x := rfl
@[simp] theorem val_get (p : Code A (Mat I J)) (i : I) (j : J) (x : A K) :
    val (.get p i j) x = val p x i j := rfl
@[simp] theorem val_matrix (f : I → J → Code A Scalar) (x : A K) :
    val (.matrix f) x = fun i j => val (f i j) x := rfl

omit [Fintype I] in
theorem val_sumList (f : I → Code A Scalar) (x : A K) (l : List I) :
    val (.sumList f l) x = (l.map fun i => val (f i) x).sum := by
  induction l <;> simp [sumList, *]

@[simp] theorem val_sumF (f : I → Code A Scalar) (x : A K) :
    val (.sumF f) x = ∑ i, val (f i) x := by
  simp [sumF,val_sumList]

namespace Frag

def prodList (f : I → Code A Scalar) : List I → Code A Scalar
  | [] => .lit true
  | i::l => .mul (f i) (prodList f l)

def prodF [Online.Numbered I] (f : I → Code A Scalar) := prodList f (Merge.Formula.indices I)

omit [Fintype I] in
theorem val_prodList (f : I → Code A Scalar) (x : A K) (l : List I) :
    val (prodList f l) x = (l.map fun i => val (f i) x).prod := by
  induction l <;> simp [prodList, *]

@[simp] theorem val_prodF [Online.Numbered I] (f : I → Code A Scalar) (x : A K) :
    val (prodF f) x = ∏ i, val (f i) x := by rw [prodF,val_prodList,Merge.Formula.product]

def both (p q : Code A Flag) := p.cond q (.flag false)
def either (p q : Code A Flag) := p.cond (.flag true) q
def opposite (p : Code A Flag) := p.cond (.flag false) (.flag true)
def everyList (f : I → Code A Flag) : List I → Code A Flag
  | [] => .flag true
  | i::l => both (f i) (everyList f l)
def every [Online.Numbered I] (f : I → Code A Flag) := everyList f (Merge.Formula.indices I)

@[simp] theorem val_both (p q : Code A Flag) (x : A K) :
    val (both p q) x = true ↔ val p x = true ∧ val q x = true := by
  simp [both]

@[simp] theorem val_either (p q : Code A Flag) (x : A K) :
    val (either p q) x = true ↔ val p x = true ∨ val q x = true := by
  by_cases h : val p x = true <;> simp [either,h]

@[simp] theorem val_opposite (p : Code A Flag) (x : A K) :
    val (opposite p) x = true ↔ ¬ val p x = true := by simp [opposite]

omit [Fintype I] in
theorem val_everyList (f : I → Code A Flag) (x : A K) (l : List I) :
    val (everyList f l) x = true ↔ ∀ i ∈ l, val (f i) x = true := by
  induction l with
  | nil => simp [everyList]
  | cons i l ih => rw [everyList,val_both,ih]; simp

omit [Fintype I] in
@[simp] theorem val_every [Online.Numbered I] (f : I → Code A Flag) (x : A K) :
    val (every f) x = true ↔ ∀ i, val (f i) x = true := by
  rw [every,val_everyList]; simp

end Frag
end Rank2.Internal

import WLMI.Circuits.PowerLoad
import WLMI.Circuits.CapsuleBound

/-! # The linear action of a single digit and of a complete digit pass -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {K : Type} [Field K] {x y z i j k m n d a b t H L N : ℕ}

namespace Power
variable {r s u v w M h D : ℕ}

open Coordinate

variable (A B : Sq K H) (k : Fin d) (X : Data K H d)

def line (A : Sq K H) (k : Fin d) (X : Data K H d) : Data K H d :=
  fun a x => ∑ y, A (x k) y * X a (Function.update x k y)

theorem line_one : line (1 : Sq K H) k X = X := by
  funext a x
  simp [line,Matrix.one_apply]

theorem line_mul : line (A*B) k X = line A k (line B k X) := by
  funext a x
  simp only [line,Matrix.mul_apply,sum_mul,mul_sum,update_self,update_idem]
  rw [sum_comm]
  simp_rw [mul_assoc]

theorem at_slice (x : Box H d) (y : Fin H) :
    slice A d k.val x (update x k y) = A (x k) y := by
  simp only [slice,of_apply]
  rw [prod_eq_single k]
  · simp
  · intro i _ e
    simp [e,Fin.ext_iff.ne.mp e]
  · simp

theorem line_eq (a : ℕ) :
    line A k X a = (slice A d k.val).mulVec (X a) := by
  funext x
  apply Fintype.sum_of_injective (fun y => update x k y)
  · intro y z e
    simpa using congrFun e k
  · intro y hy
    refine mul_eq_zero_of_left ?_ _
    by_contra hn
    refine hy ⟨y k,funext fun i => ?_⟩
    by_cases e : i = k
    · subst i; simp
    · exact (update_of_ne e _ _).trans (unchanged hn i (fun h => e (Fin.ext h)))
  · intro y; exact congrArg (· * X a (update x k y)) (at_slice A k x y).symm

def prefixAct (A : Sq K H) (X : Data K H d) (k : ℕ) : Data K H d :=
  fun a => (prefixMap A id d k).mulVec (X a)

theorem prefix_zero : prefixAct A X 0 = X := by
  have h : prefixMap A id d 0 = 1 := by
    ext x y
    rw [Coordinate.initial]; simp [project,delta,Matrix.one_apply]
  funext a
  unfold prefixAct
  rw [h,Matrix.one_mulVec]

theorem prefix_full : prefixAct A X d = act A X := by
  unfold prefixAct act
  rw [Coordinate.final]; rfl

theorem next_digit : line A k (prefixAct A X k.val) = prefixAct A X (k.val+1) := by
  funext a
  rw [line_eq]
  unfold prefixAct
  rw [Matrix.mulVec_mulVec,Coordinate.insert A id A (fun _ _ => rfl)]

end Power
end WLMI.Design
end

/-! # Padding and grouping the inner summation -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {K : Type} [Field K] {x y z i j k m n d a b t H L N : ℕ}

namespace Power
variable {r s u v w M h D : ℕ}

theorem sum_high (g : ℕ → K) (h : n ≤ m) (hz : ∀ r, n ≤ r → g r = 0) :
    ∑ r : Fin m, g r = ∑ j : Fin n, g j := by
  symm
  apply Fintype.sum_of_injective _ (Fin.castLE_injective h)
  · intro i hi
    apply hz
    by_contra! e
    exact hi ⟨⟨i,e⟩,rfl⟩
  · intro i; rfl

theorem grouped (g : ℕ → K) (h : n ≤ y^d*j) (hz : ∀ r, n ≤ r → g r = 0) :
    ∑ b : Fin j, ∑ t : Fin (y^d), g (t.val+y^d*b.val) = ∑ k : Fin n, g k := by
  rw [← Fintype.sum_prod_type' (fun b : Fin j => fun t : Fin (y^d) => g (t.val+y^d*b.val))]
  refine (Equiv.sum_comp finProdFinEquiv (fun i : Fin (j*y^d) => g i.val)).trans ?_
  exact sum_high g (h.trans_eq (mul_comm ..)) hz

theorem padded (X : Tab K m n) (Y : Tab K n w) (h : n ≤ y^d*j) (a : Fin m) (b : Fin w) :
    ∑ q : Fin j, ∑ t : Fin (y^d), readTab X a (t.val+y^d*q.val) *
      readTab Y (t.val+y^d*q.val) b = MM.mul X Y a b := by
  let g := fun r => readTab X a r * readTab Y r b
  have hz : ∀ r, n ≤ r → g r = 0 :=
    fun r h => by simp [g,high_col,not_lt.mpr h]
  simpa only [g,tab_val,MM.mul] using grouped g h hz

theorem padded_one (X : Tab K m w) (Y : Tab K w n) (h : w ≤ z^d) (a : Fin m) (b : Fin n) :
    ∑ t : Fin (z^d), readTab X a t * readTab Y t b = MM.mul X Y a b := by
  let g := fun r => readTab X a r * readTab Y r b
  have hz : ∀ r, w ≤ r → g r = 0 :=
    fun r h => by simp [g,high_col,not_lt.mpr h]
  simpa only [g,tab_val,MM.mul] using sum_high g h hz

end Power
end WLMI.Design
end

/-! # The two orientations of the amplified rectangular product -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {K : Type} [Field K] {x y z i j k m n d a b t H L N : ℕ}

namespace Power
variable {r s u v w M h D : ℕ}

variable {A B C : Sq K H} {hxy : x*y ≤ H} {hyz : y*z ≤ H} {hxz : x*z ≤ H}

def contract (j : ℕ) (V W : Data K H d) : Data K H d :=
  fun q u => ∑ b : Fin j, V (b.val+j*q) u * W b u

def expand (j : ℕ) (V W : Data K H d) : Data K H d :=
  fun q u => V (q/j) u * W (q%j) u

def first (x y z j d : ℕ) (A B C : Sq K H) (X Y : Sheet K) : Data K H d :=
  act Cᵀ (contract j
    (act A (input x y H d X (· / j) (· % j)))
    (act B (input y z H d Y id (fun _ => 0))))

def second (x y z j d : ℕ) (A B C : Sq K H) (X Y : Sheet K) : Data K H d :=
  act Aᵀ (expand j
    (act C (input x z H d X id (fun _ => 0)))
    (act B (input y z H d (fun i k => Y k i) id (fun _ => 0))))

theorem copy_div {s : ℕ} (e : s < j) (q : ℕ) : (s+j*q)/j = q := by
  have hj : 0 < j := Nat.zero_lt_of_lt e
  rw [Nat.add_mul_div_left _ _ hj,Nat.div_eq_of_lt e,zero_add]

theorem copy_mod {s : ℕ} (e : s < j) (q : ℕ) : (s+j*q)%j = s := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e]

theorem first_result (h : IsProduct hxy hyz hxz A B C)
    (X : Tab K m n) (Y : Tab K n w) (hp : n ≤ y^d*j)
    (hx : 0 < x) (a : Fin m) (b : Fin w) (hb : b.val < z^d) :
    first x y z j d A B C (readTab X) (readTab Y) (block x d a)
      (combine hxz (localIndex hx d a,⟨b,hb⟩)) = MM.mul X Y a b := by
  let u := block x d a
  let r : Flat x z d := (localIndex hx d a,⟨b,hb⟩)
  unfold first
  rw [transposed,← padded X Y hp]
  simp only [contract,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  simp only [loaded hxy,loaded hyz,copy_div q.isLt,copy_mod q.isLt,id_eq]
  have e := forward h (tile x y d (readTab X) u q) (tile y z d (readTab Y) q 0) r
  refine e.trans ?_
  apply sum_congr rfl
  intro i _
  simp only [tile,r,u,read_block,mul_zero,add_zero]

theorem second_result (h : IsProduct hxy hyz hxz A B C)
    (X : Tab K m w) (Y : Tab K w n) (hp : w ≤ z^d) (hh : n ≤ y^d*j)
    (hx : 0 < x) (hy : 0 < y) (a : Fin m) (b : Fin n) :
    second x y z j d A B C (readTab X) (readTab Y) (block y d b + j*block x d a)
      (combine hxy (localIndex hx d a,localIndex hy d b)) = MM.mul X Y a b := by
  let u := block x d a
  let v := block y d b
  let r : Flat x y d := (localIndex hx d a,localIndex hy d b)
  unfold second
  rw [transposed,← padded_one X Y hp]
  simp only [expand,copy_div (block_lt hh b),copy_mod (block_lt hh b),loaded hxz,loaded hyz,id_eq]
  have e := backward h (tile x z d (readTab X) u 0)
    (tile y z d (fun i k => readTab Y k i) v 0) r
  refine e.trans ?_
  apply sum_congr rfl
  intro i _
  simp only [tile,r,u,v,read_block,mul_zero,add_zero]

end Power
end WLMI.Design
end

/-! # Locating every addressed element in the fixed-capacity arrays -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {K : Type} [Field K] {x y z i j k m n d a b t H L N : ℕ}

namespace Power
variable {r s u v w M h D : ℕ}

variable {P : ℕ}

def mark (M i : ℕ) (x : Box H d) := i + M*code x
def stride (M H k : ℕ) := M*H^k
def slot (H S i : ℕ) := i / S % H
def start (H S i : ℕ) := i - S * slot H S i

def Holds (p : 0 < P) (M : ℕ) (v : Fin P → K) (F : Data K H d) :=
  ∀ a < M, ∀ x, v (addr p (mark M a x)) = F a x

theorem mark_lt (h : i < M) (x : Box H d) : mark M i x < H^d*M := by
  rw [mul_comm (H^d)]
  exact (Nat.add_lt_add_right h _).trans_le (by
    rw [add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (code_lt x))

theorem mark_div (h : i < M) (x : Box H d) : mark M i x / M = code x := copy_div h _
theorem mark_mod (h : i < M) (x : Box H d) : mark M i x % M = i := copy_mod h _

theorem mark_slot (h : i < M) (x : Box H d) (k : Fin d) :
    slot H (stride M H k) (mark M i x) = (x k).val := by
  unfold slot stride
  rw [← Nat.div_div_eq_div_mul,mark_div h]
  exact digit_code x k

theorem code_update (x : Box H d) (k : Fin d) (y : Fin H) :
    code (update x k y) + H^k.val * (x k).val = code x + H^k.val * y.val := by
  rw [code,code,finFunctionFinEquiv_apply,finFunctionFinEquiv_apply]
  rw [←add_sum_erase _ _ (mem_univ k),←add_sum_erase _ (fun i : Fin d => (x i).val*H^i.val)
    (mem_univ k),update_self]
  have e : (∑ i ∈ univ.erase k, (update x k y i).val * H^i.val) =
      ∑ i ∈ univ.erase k, (x i).val * H^i.val :=
    sum_congr rfl fun _ hi => by rw [update_of_ne (mem_erase.mp hi).1]
  rw [e]
  ring

theorem mark_update (h : i < M) (x : Box H d) (k : Fin d) (y : Fin H) :
    start H (stride M H k) (mark M i x) + stride M H k*y.val =
      mark M i (update x k y) := by
  unfold start
  rw [mark_slot h]
  have lo : H^k.val*(x k).val ≤ code x := by
    rw [code,finFunctionFinEquiv_apply,mul_comm]
    exact single_le_sum (f:=fun j : Fin d => (x j).val*H^j.val)
      (fun _ _ => Nat.zero_le _) (mem_univ k)
  unfold stride mark
  rw [mul_assoc,mul_assoc]
  have el := Nat.mul_le_mul_left M lo
  have e := congrArg (fun t => M*t) (code_update x k y)
  rw [mul_add,mul_add] at e
  omega

end Power
end WLMI.Design
end

/-! # Exact multiplicities in the packed vector layout -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {K : Type} [Field K] {x y z i j k m n d a b t H L N : ℕ}

namespace Power
variable {r s u v w M h D : ℕ}

variable {P : ℕ}

def numbering (M H d : ℕ) : Box H d × Fin M ≃ Fin (H^d*M) :=
  (finFunctionFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

theorem cells (g : ℕ → ℕ) (h : M ≤ P) :
    (∑ i : Fin P, if i.val < M then g i else 0) = ∑ i : Fin M, g i := by
  symm
  apply Fintype.sum_of_injective _ (Fin.castLE_injective h)
  · intro i hi
    have e : ¬ i.val < M := fun e => hi ⟨⟨_,e⟩,rfl⟩
    rw [ite_eq_right e]
  · intro i; simp

theorem digit_count (k : Fin d) (f : Fin H → ℕ) :
    (∑ x : Box H d, f (x k)) * H = H^d * ∑ r, f r := by
  let e := Equiv.piSplitAt k (fun _ => Fin H)
  let g := fun z : Fin H × ({j : Fin d // j ≠ k} → Fin H) => f z.1
  change (∑ x, g (e x)) * H = _
  rw [Equiv.sum_comp e]
  have h := Fintype.card_congr e
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] at h
  rw [h,Fintype.sum_prod_type]
  simp only [g,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul,←mul_sum]
  ac_rfl

def rowWork (P M H d k : ℕ) (w : ℕ → ℕ) :=
  ∑ q : Fin P, if q.val < H^d*M then w (slot H (stride M H k) q) else 0

theorem row_count (w : ℕ → ℕ) (h : H^d*M ≤ P) (k : Fin d) :
    rowWork P M H d k w * H = (H^d*M) * ∑ r : Fin H, w r := by
  unfold rowWork
  rw [cells (fun i => w (slot H (stride M H k) i)) h]
  rw [←Equiv.sum_comp (numbering M H d) (fun i => w (slot H (stride M H k) i))]
  rw [Fintype.sum_prod_type]
  change (∑ x : Box H d, ∑ i : Fin M, w (slot H (stride M H k) (mark M i x))) * H = _
  have g (x : Box H d) (i : Fin M) :
      w (slot H (stride M H k) (mark M i x)) = w (x k) := by rw [mark_slot i.isLt]
  simp only [g,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,←mul_sum]
  rw [mul_assoc,digit_count k (fun i => w i)]
  ac_rfl

theorem work_bound (w : ℕ → ℕ) (hh : 0 < H) (h : H^d*M ≤ P) (k : Fin d)
    (ht : (H^d*M) * ∑ r : Fin H, w r ≤ P*H) :
    rowWork P M H d k w ≤ P := by
  apply Nat.le_of_mul_le_mul_right _ hh
  rw [row_count w h k]
  exact ht

end Power
end WLMI.Design
end

/-! # Running the candidate search on a prefix of an input alphabet -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E N H B w J i j r u v : ℕ}

def getSeed (t N : ℕ) (hl : 0 < l) (s : Alphabet K l) : Fin N → K := fun i =>
  if t ≤ i.val then 0 else s (addr hl i.val)

def seedCode (t N : ℕ) (hl : 0 < l) :
    Build K (getSeed (K:=K) t N hl) (1+N*50) := by
  unfold getSeed
  apply Build.limit
  · exact Build.table (Build.cond
      (natLE (natural t) ((atom .snd).seq (atom .val)))
      (atom .kzero)
      (Build.read (atom .fst) (((atom .snd).seq (atom .val)).seq (addrCode hl))))
  · norm_num; ring_nf; omega

def heads (t N : ℕ) (hl : 0 < l) (p : Limits) (s : Alphabet K l) :
    Hub K N 1 × Limits := ((fun _ => 0,getSeed t N hl s),p)

def headsCode (t N : ℕ) (hl : 0 < l) (p : Limits) :
    Build K (heads (K:=K) t N hl p) (50+N*50) := by
  unfold heads
  apply Build.limit
  · exact ((Build.table (atom .nzero)).pair (seedCode t N hl)).pair
      ((natural _).pair ((natural _).pair ((natural _).pair
        ((natural _).pair (natural _)))))
  · omega

mirror_code WLMI.Design.seedCode
mirror_code WLMI.Design.headsCode

def runSmall (f : Expr settings recipe) (t : ℕ) (hn : 0 < N) (hl : 0 < l) (p : Limits)
    (s : Alphabet K l) : Recipe K N :=
  f.eval hn (getSeed t N hl s) (fun _ => 0) p

def smallTime (f : Expr settings recipe) (N : ℕ) := 50+N*50+f.time N

theorem smallPoly (f : Expr settings recipe) : Poly (smallTime f) :=
  ((Poly.const 50).add (Poly.nat.mul (Poly.const 50))).add f.poly

def smallCode (f : Expr settings recipe) (t : ℕ) (hn : 0 < N) (hl : 0 < l) (p : Limits) :
    Build K (runSmall (K:=K) f t hn hl p) (smallTime f N) :=
  (headsCode t N hl p).seq (f.impl hn (k:=1) fun _ => 0)

def smallRel (S : Twin.Link K L) (N : ℕ) : Twin.Link (Recipe K N) (Recipe L N) :=
  recipe.rel S N

theorem smallPaired (f : Expr settings recipe) (t : ℕ) (hn : 0 < N) (hl : 0 < l) (p : Limits)
    (S : Twin.Link K L) :
    Twin.Program S (Twin.vec (Fin l) S) (smallRel S N)
      (smallCode f t hn hl p).program (smallCode f t hn hl p).program :=
  .seq (Twin.Proofs.WLMI.Design.headsCode S t N hl p) (f.paired hn (k:=1) (fun _ => 0) S)

theorem seed_eq (hn : 0 < N) (hl : 0 < l) (h : t ≤ l) (s : Weave.Good K l) :
    getSeed t N hl s.val =
      (Stage.mk t N hn ⟨Twin.world K,trim h s.val,trim_distinct h s.property⟩).seed := by
  funext i
  by_cases e : i.val < t
  · simp [getSeed,Stage.seed,e,trim,addr,not_le.mpr e,e.trans_le h]
  · simp [getSeed,Stage.seed,e,not_lt.mp e]

end WLMI.Design
end

/-! # Compiling a small linear map into lists of its nonzero entries -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E N H B w J i j r u v : ℕ}

namespace Power
variable {P M D S : ℕ}

abbrev Row (K : Type) := List (ℕ × K)

def make (H : ℕ) (R : Fin N → K) : Row K :=
  (List.finRange N).foldr (fun j l =>
    if H ≤ j.val then l else if R j = 0 then l else (j.val,R j)::l) []

def dot (v : ℕ → K) (l : Row K) : K :=
  (l.map (fun u => u.2 * v u.1)).sum

theorem sum_make {A : Type} [AddCommMonoid A] (hn : 0 < N)
    (h : H ≤ N) (R : Fin N → K) (g : ℕ × K → A) :
    ((make H R).map g).sum =
      ∑ j : Fin H, if R (addr hn j.val) = 0 then 0 else g (j.val,R (addr hn j.val)) := by
  let w := fun j : Fin N => if H ≤ j.val then (0 : A)
    else if R j = 0 then 0 else g (j.val,R j)
  trans ∑ j : Fin N, w j
  · rw [← List.toFinset_finRange N, List.sum_toFinset _ (List.nodup_finRange N)]
    unfold make
    induction List.finRange N with
    | nil => rfl
    | cons j js ih =>
      simp only [List.foldr_cons,List.map_cons,List.sum_cons]
      by_cases h₁ : H ≤ j.val
      · simp [w,h₁,ih]
      · by_cases h₂ : R j = 0 <;> simp [w,h₁,h₂,ih]
  · symm
    apply Fintype.sum_of_injective _ (Fin.castLE_injective h)
    · intro j hj
      have e : H ≤ j.val := le_of_not_gt fun e => hj ⟨⟨_,e⟩,rfl⟩
      simp [w,e]
    · intro j
      have e : addr hn j.val = Fin.castLE h j := by simp [addr,j.isLt.trans_le h]; rfl
      simp only [w,e,Fin.val_castLE,ite_eq_right (not_le.mpr j.isLt)]

theorem make_length (hn : 0 < N) (h : H ≤ N) (R : Fin N → K) :
    (make H R).length =
      ∑ j : Fin H, if R (addr hn j.val) = 0 then 0 else 1 := by
  rw [←sum_make hn h R (fun _ => 1)]
  simp

theorem dot_make (hn : 0 < N) (h : H ≤ N) (R : Fin N → K) (v : ℕ → K) :
    dot v (make H R) = ∑ j : Fin H, R (addr hn j.val)*v j.val := by
  rw [dot,sum_make hn h]
  apply sum_congr rfl
  intro j _
  split
  · simp_all
  · rfl

def rows (H : ℕ) (A : Tab K N N) := fun i => make H (A i)

theorem total_length (hn : 0 < N) (h : H ≤ N) (A : Tab K N N) :
    ∑ i : Fin H, (rows H A (addr hn i.val)).length = nz (square H hn A) := by
  unfold rows nz square
  simp only [make_length hn h,Matrix.of_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : A (addr hn i.val) (addr hn j.val) = 0 <;> simp [e]

def makeCode :
    Build K (fun x : ℕ × (Fin N → K) => make x.1 x.2) (3+N*100) := by
  apply Build.limit
  · apply Build.fold (X:=ℕ × (Fin N → K)) (Y:=Row K) (f:=fun _ => []) (n:=N) (g:=fun x j l =>
      if x.1 ≤ j.val then l else if x.2 j = 0 then l else (j.val,x.2 j)::l)
    · exact atom .emptyList
    · exact Build.cond (natLE (atom .fst).proj₁ ((atom .snd).proj₁.seq (atom .val)))
        (atom .snd).proj₂
        (Build.cond (isZero (Build.read (atom .fst).proj₂ (atom .snd).proj₁))
          (atom .snd).proj₂
          (push (((atom .snd).proj₁.seq (atom .val)).pair
            (Build.read (atom .fst).proj₂ (atom .snd).proj₁)) (atom .snd).proj₂))
  · norm_num; ring_nf; omega

def rowsCode :
    Build K (fun x : ℕ × Tab K N N => rows x.1 x.2) (1+N*(50+N*100)) := by
  apply Build.limit
  · exact Build.table (((atom .fst).proj₁.pair
      (Build.read (atom .fst).proj₂ (atom .snd))).seq makeCode)
  · ring_nf; omega

mirror_code WLMI.Design.Power.makeCode
mirror_code WLMI.Design.Power.rowsCode

end Power
end WLMI.Design
end

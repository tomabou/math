import WLMI.Products.IndexedCost
import WLMI.Products.ArrayDot

/-! # Bounded loops for index powers -/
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

variable {X Y : Type}

def countIn (n : ℕ) :
    Build K (fun z : X × Fin n × Y => (z.1,n-1-z.2.1.val,z.2.2)) 35 := by
  apply Build.limit
  · exact (atom .fst).pair
      ((subC (natural (n-1)) (finC (atom .snd).proj₁)).pair (atom .snd).proj₂)
  · decide

def repeatC {f : X → Y} {g : X → ℕ → Y → Y} (n : ℕ) (p : Build K f a)
    (q : Build K (fun z : X × ℕ × Y => g z.1 z.2.1 z.2.2) b) :
    Build K (fun x => iterate (g x) (f x) n) (1+(a+n*(35+b+3))) :=
  (Build.fold (n:=n) (g:=fun x i y => g x (n-1-i.val) y) p ((countIn n).seq q)).equal
    fun x => loop_eq n (g x) (f x)

theorem index_power (x d : ℕ) :
    iterate (fun _ y => y*x) 1 d = x^d := by
  induction d with
  | zero => simp [iterate]
  | succ d ih => rw [iterate,ih,pow_succ]

def powCode (d : ℕ) : Build K (fun x : ℕ => x^d) (3+d*50) := by
  apply Build.limit
  · exact (repeatC d (g:=fun (x : ℕ) _ y => y*x) (atom .oneNat)
      (mulC (atom .snd).proj₂ (atom .fst))).equal (fun x => index_power x d)
  · omega

def powC {f : X → ℕ} (d : ℕ) (p : Build K f a) :
    Build K (fun x => (f x)^d) (a+(3+d*50)) := p.seq (powCode d)

theorem index_part (x k d : ℕ) :
    iterate (fun i y => if i < k then y*x else y) 1 d = x^min k d := by
  induction d with
  | zero => simp [iterate]
  | succ d ih =>
    rw [iterate,ih]
    by_cases e : d < k
    · rw [ite_eq_left e,min_eq_right e.le,min_eq_right e,pow_succ]
    · rw [ite_eq_right e,min_eq_left (by omega),min_eq_left (by omega)]

def partCode (d : ℕ) :
    Build K (fun z : ℕ × Fin d => z.1 ^ z.2.val) (3+d*100) := by
  let step : Build K (fun z : (ℕ × Fin d) × ℕ × ℕ =>
      if z.2.1 < z.1.2.val then z.2.2*z.1.1 else z.2.2) 60 := by
    apply Build.limit
    · indexes
    · decide
  apply Build.limit
  · apply (repeatC d (g:=fun (x : ℕ × Fin d) i y =>
        if i < x.2.val then y*x.1 else y) (atom .oneNat) step).equal
    intro z
    rw [index_part,min_eq_left z.2.isLt.le]
  · omega

def partC {f : X → ℕ} {g : X → Fin d} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => (f x) ^ (g x).val) (a+b+1+(3+d*100)) := (p.pair q).seq (partCode d)

mirror_code WLMI.Design.Power.countIn
mirror_code WLMI.Design.Power.repeatC
mirror_code WLMI.Design.Power.powCode
mirror_code WLMI.Design.Power.powC
mirror_code WLMI.Design.Power.partCode
mirror_code WLMI.Design.Power.partC

end Power
end WLMI.Design
end

/-! # Summing over a fixed number of digits and checking their ranges -/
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

variable {X : Type}

theorem add_digits (f : Fin d → ℕ) :
    (List.finRange d).foldr (fun i y => f i+y) 0 = ∑ i, f i := by
  rw [←List.sum_ofFn, List.ofFn_eq_map]
  induction List.finRange d with
  | nil => rfl
  | cons i l ih => simp [ih]

def sumC {f : X → Fin d → ℕ}
    (p : Build K (fun z : X × Fin d => f z.1 z.2) a) :
    Build K (fun x => ∑ i, f x i) (3+d*(17+a)) := by
  apply Build.limit
  · exact (Build.fold (g:=fun x i y => f x i+y) (atom .nzero)
      (nadd (((atom .fst).pair (atom .snd).proj₁).seq p) (atom .snd).proj₂)).equal
      fun x => add_digits (f x)
  · ring_nf; omega

def digitC {f g : X → ℕ} {q : X → Fin d} (p : Build K f a)
    (v : Build K q b) (s : Build K g c) :
    Build K (fun z => digit (f z) (q z).val (g z)) (c+(a+b+1+(3+d*100))+3+a+3) :=
  modC (divC s (partC p v)) p

def withinCode (d : ℕ) :
    Build K (fun z : ℕ × ℕ × ℕ × ℕ => decide (within z.1 z.2.1 z.2.2.1 d z.2.2.2))
      (10+d*(200+d*100)) := by
  let q : Build K (fun z : (ℕ × ℕ × ℕ × ℕ) × Fin d =>
      if digit z.1.2.2.1 z.2.val z.1.2.2.2 < z.1.1*z.1.2.1 then 0 else (1 : ℕ))
      (150+d*100) := by
    apply Build.limit
    · exact Build.cond (lessC
        (digitC (atom .fst).proj₂.proj₂.proj₁ (atom .snd) (atom .fst).proj₂.proj₂.proj₂)
        (mulC (atom .fst).proj₁ (atom .fst).proj₂.proj₁))
        (atom .nzero) (atom .oneNat)
    · norm_num; omega
  apply Build.limit
  · apply (nEq (sumC (f:=fun (z : ℕ × ℕ × ℕ × ℕ) (k : Fin d) =>
        if digit z.2.2.1 k z.2.2.2 < z.1*z.2.1 then 0 else 1) q) (atom .nzero)).equal
    intro z
    apply decide_eq_decide.mpr
    simp [within,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  · ring_nf; omega

mirror_code WLMI.Design.Power.sumC
mirror_code WLMI.Design.Power.digitC
mirror_code WLMI.Design.Power.withinCode

end Power
end WLMI.Design
end

/-! # One pass of a linear circuit on one digit of a vector -/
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

def dispatch (hn : 0 < N) (P H S T : ℕ) (R : Fin N → Row K) : Tasks K P :=
  fun q => (if q.val < T then R (addr hn (slot H S q.val)) else [],
    start H S q.val,S)

def send (hn : 0 < N) (hp : 0 < P) (H S T : ℕ) (A : Tab K N N) (v : Vec K P) :=
  doTasks hp v (dispatch hn P H S T (rows H A))

theorem dispatch_work (hn : 0 < N) (P H M : ℕ) (k : Fin d) (R : Fin N → Row K) :
    work (dispatch hn P H (stride M H k) (H^d*M) R) =
      rowWork P M H d k (fun i => (R (addr hn i)).length) := by
  unfold work dispatch rowWork
  apply sum_congr rfl
  intro q _
  split <;> rfl

theorem send_ok (hn : 0 < N) (hp : 0 < P) (hh : 0 < H) (he : H ≤ N)
    (k : Fin d) (h : H^d*M ≤ P) (A : Tab K N N)
    (hw : H^d*M*nz (square H hn A) ≤ P*H)
    (v : Vec K P) (X : Data K H d) (hv : Holds hp M v X) :
    Holds hp M (send hn hp H (stride M H k) (H^d*M) A v)
      (line (square H hn A) k X) := by
  unfold send
  rw [doTasks_eq]
  · intro a ha x
    have hu := mark_lt ha x
    have e : (addr hp (mark M a x)).val = mark M a x := by
      simp [addr,hu.trans_le h]
    simp only [applyTasks,value,dispatch,e,ite_eq_left hu,mark_slot ha,rows,
      dot_make hn he,access,line,square,Matrix.of_apply]
    apply sum_congr rfl
    intro y _
    rw [mark_update ha,hv a ha]
  · rw [dispatch_work]
    apply work_bound _ hh h k
    rw [total_length hn he]
    exact hw

abbrev Batch (K : Type) (N : ℕ) := ℕ × ℕ × ℕ × (Fin N → Row K)
abbrev MoveIn (K : Type) (N P : ℕ) := ℕ × ℕ × ℕ × Tab K N N × Vec K P

def dispatchCode (hn : 0 < N) (P : ℕ) :
    Build K (fun z : Batch K N =>
      dispatch hn P z.1 z.2.1 z.2.2.1 z.2.2.2) (1+P*300) := by
  apply Build.limit
  · unfold dispatch start slot
    apply Build.table
    indexes
    exact atom .emptyList
  · norm_num; ring_nf; omega

def sendCost (N P : ℕ) := 100+N*(50+N*100)+P*800

def sendCode (hn : 0 < N) (hp : 0 < P) :
    Build K (fun z : MoveIn K N P =>
      send hn hp z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (sendCost N P) := by
  let q : Build K (fun z : MoveIn K N P =>
      (z.1,z.2.1,z.2.2.1,rows z.1 z.2.2.2.1)) (50+N*(50+N*100)) := by
    apply Build.limit
    · exact (atom .fst).pair ((atom .snd).proj₁.pair
        ((atom .snd).proj₂.proj₁.pair
          (((atom .fst).pair (atom .snd).proj₂.proj₂.proj₁).seq rowsCode)))
    · omega
  apply Build.limit
  · exact ((atom .snd).proj₂.proj₂.proj₂.pair (q.seq (dispatchCode hn P))).seq
      (tasksCode hp)
  · unfold sendCost; omega

mirror_code WLMI.Design.Power.dispatchCode
mirror_code WLMI.Design.Power.sendCode

end Power
end WLMI.Design
end

/-! # Executing a chain of small matrices in multiplication order -/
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

abbrev Book (K : Type) (N : ℕ) := Fin N → Tab K N N

def executeChain (hn : 0 < N) (hp : 0 < P) (H S T R : ℕ) (A : Book K N)
    (v : Vec K P) : Vec K P :=
  (List.finRange R).foldr (fun i z => send hn hp H S T (A (addr hn i.val)) z) v

def Safe (hn : 0 < N) (A : Book K N) (H T R P : ℕ) :=
  ∀ i < R, T*nz (plates H hn A i) ≤ P*H

theorem execute_ok (hn : 0 < N) (hp : 0 < P) (hh : 0 < H) (he : H ≤ N)
    (k : Fin d) (h : H^d*M ≤ P) (A : Book K N) {R : ℕ}
    (hw : Safe hn A H (H^d*M) R P)
    (v : Vec K P) (X : Data K H d) (hv : Holds hp M v X) :
    Holds hp M (executeChain hn hp H (stride M H k) (H^d*M) R A v)
      (line (compose (plates H hn A) R) k X) := by
  induction R generalizing v X with
  | zero =>
    rw [compose,line_one]
    exact hv
  | succ R ih =>
    rw [compose,line_mul]
    unfold executeChain
    rw [List.finRange_succ_last,List.foldr_append,List.foldr_map,List.foldr_cons,List.foldr_nil]
    apply ih (fun i e => hw i (by omega))
    exact send_ok hn hp hh he k h _ (hw R (Nat.lt_succ_self _)) v X hv

abbrev ChainIn (K : Type) (N P : ℕ) := ℕ × ℕ × ℕ × Book K N × Vec K P

def chainCost (R N P : ℕ) := 20+R*(103+sendCost N P)

def chainStep (hn : 0 < N) (R P : ℕ) :
    Build K (fun z : ChainIn K N P × Fin R × Vec K P =>
      (z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2.1 (addr hn z.2.1.val),z.2.2)) 100 := by
  apply Build.limit
  · indexes
  · decide

def chainCode (hn : 0 < N) (hp : 0 < P) (R : ℕ) :
    Build K (fun z : ChainIn K N P =>
      executeChain hn hp z.1 z.2.1 z.2.2.1 R z.2.2.2.1 z.2.2.2.2)
      (chainCost R N P) := by
  apply Build.limit
  · exact Build.fold (g:=fun (x : ChainIn K N P) (i : Fin R) v =>
      send hn hp x.1 x.2.1 x.2.2.1 (x.2.2.2.1 (addr hn i.val)) v)
      (atom .snd).proj₂.proj₂.proj₂ ((chainStep hn R P).seq (sendCode hn hp))
  · unfold chainCost; ring_nf; omega

mirror_code WLMI.Design.Power.chainStep
mirror_code WLMI.Design.Power.chainCode

end Power
end WLMI.Design
end

/-! # Running all digits of a tensor power -/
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

def digitStep (hn : 0 < N) (hp : 0 < P) (H T R : ℕ) (A : Book K N)
    (_ : ℕ) (p : ℕ × Vec K P) :=
  (p.1*H,executeChain hn hp H p.1 T R A p.2)

def amplify (hn : 0 < N) (hp : 0 < P) (H M R d : ℕ) (A : Book K N)
    (v : Vec K P) :=
  (iterate (digitStep hn hp H (H^d*M) R A) (M,v) d).2

theorem partial_ok (hn : 0 < N) (hp : 0 < P) (hh : 0 < H) (he : H ≤ N)
    (h : H^d*M ≤ P) (A : Book K N) {R : ℕ} (hw : Safe hn A H (H^d*M) R P)
    (v : Vec K P) (X : Data K H d) (hv : Holds hp M v X)
    (k : ℕ) (hk : k ≤ d) :
    let result := iterate (digitStep hn hp H (H^d*M) R A) (M,v) k
    result.1 = stride M H k ∧ Holds hp M result.2
      (prefixAct (compose (plates H hn A) R) X k) := by
  induction k with
  | zero => simp only [iterate,stride,pow_zero,mul_one,prefix_zero]; exact ⟨trivial,hv⟩
  | succ k ih =>
    obtain ⟨e,u⟩ := ih (by omega)
    simp only [iterate,digitStep,e]
    constructor
    · simp only [stride,pow_succ,mul_assoc]
    · rw [←next_digit _ (⟨k,hk⟩ : Fin d)]
      exact execute_ok hn hp hh he ⟨k,hk⟩ h A hw _ _ u

theorem amplify_ok (hn : 0 < N) (hp : 0 < P) (hh : 0 < H) (he : H ≤ N)
    (h : H^d*M ≤ P) (A : Book K N) {R : ℕ} (hw : Safe hn A H (H^d*M) R P)
    (v : Vec K P) (X : Data K H d) (hv : Holds hp M v X) :
    Holds hp M (amplify hn hp H M R d A v) (act (compose (plates H hn A) R) X) := by
  rw [←prefix_full]
  exact (partial_ok hn hp hh he h A hw v X hv d le_rfl).2

abbrev MapIn (K : Type) (N P : ℕ) := ℕ × ℕ × Book K N × Vec K P
abbrev DigitIn (K : Type) (N P : ℕ) := MapIn K N P × ℕ × ℕ × Vec K P

def amplifyCost (R d N P : ℕ) := 30+d*(200+d*50+chainCost R N P)

def stepCode (hn : 0 < N) (hp : 0 < P) (R d : ℕ) :
    Build K (fun z : DigitIn K N P => digitStep hn hp z.1.1 (z.1.1^d*z.1.2.1)
      R z.1.2.2.1 z.2.1 z.2.2) (150+d*50+chainCost R N P) := by
  let s : Build K (fun z : DigitIn K N P =>
      (z.1.1,z.2.2.1,z.1.1^d*z.1.2.1,z.1.2.2.1,z.2.2.2)) (100+d*50) := by
    apply Build.limit
    · exact (atom .fst).proj₁.pair ((atom .snd).proj₂.proj₁.pair
        ((mulC (powC d (atom .fst).proj₁) (atom .fst).proj₂.proj₁).pair
        ((atom .fst).proj₂.proj₂.proj₁.pair (atom .snd).proj₂.proj₂)))
    · omega
  apply Build.limit
  · exact (mulC (atom .snd).proj₂.proj₁ (atom .fst).proj₁).pair (s.seq (chainCode hn hp R))
  · omega

def amplifyCode (hn : 0 < N) (hp : 0 < P) (R d : ℕ) :
    Build K (fun z : MapIn K N P => amplify hn hp z.1 z.2.1 R d z.2.2.1 z.2.2.2)
      (amplifyCost R d N P) := by
  apply Build.limit
  · exact (repeatC d (g:=fun z : MapIn K N P => digitStep hn hp z.1 (z.1^d*z.2.1) R z.2.2.1)
      ((atom .snd).proj₁.pair (atom .snd).proj₂.proj₂) (stepCode hn hp R d)).proj₂
  · unfold amplifyCost; ring_nf; omega

mirror_code WLMI.Design.Power.stepCode
mirror_code WLMI.Design.Power.amplifyCode

end Power
end WLMI.Design
end

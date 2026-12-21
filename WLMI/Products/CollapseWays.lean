import WLMI.Products.AmplifiedMap

/-! # Reusing powered circuits in the reverse direction -/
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

open Matrix
variable {R : ℕ}

def turn (A : Tab K m n) : Tab K n m := fun i j => A j i

def turnBook (hn : 0 < N) (R : ℕ) (A : Book K N) : Book K N :=
  fun i => turn (A (addr hn (R-1-i.val)))

theorem turn_at (hn : 0 < N) (H : ℕ) (A : Book K N) (e : R ≤ N) (i : ℕ) (hi : i < R) :
    plates H hn (turnBook hn R A) i = (plates H hn A (R-1-i))ᵀ := by
  have g : (addr hn i).val = i := by simp [addr,hi.trans_le e]
  unfold plates turnBook
  rw [g]
  rfl

theorem compose_cons (A : ℕ → Sq K H) (R : ℕ) :
    compose A (R+1) = A 0 * compose (fun i => A (i+1)) R := by
  induction R with
  | zero => simp [compose]
  | succ k ih => rw [compose,ih,compose,mul_assoc]

theorem compose_reverse (A B : ℕ → Sq K H) (R : ℕ)
    (h : ∀ i < R, B i = (A (R-1-i))ᵀ) :
    compose B R = (compose A R)ᵀ := by
  induction R generalizing B with
  | zero => simp [compose]
  | succ k ih =>
    rw [compose_cons,compose,transpose_mul,h 0 (by omega),tsub_zero,Nat.add_sub_cancel]
    rw [ih]
    intro i hi
    rw [h (i+1) (by omega),show k+1-1-(i+1) = k-1-i by omega]

theorem compose_turn (hn : 0 < N) (H : ℕ) (A : Book K N) (e : R ≤ N) :
    compose (plates H hn (turnBook hn R A)) R = (compose (plates H hn A) R)ᵀ :=
  compose_reverse _ _ R (turn_at hn H A e)

theorem safe_turn (hn : 0 < N) (H : ℕ) {T : ℕ} (A : Book K N) (e : R ≤ N)
    (hw : Safe hn A H T R P) :
    Safe hn (turnBook hn R A) H T R P := by
  intro i hi
  rw [turn_at hn H A e i hi,nz_transpose]
  exact hw _ (by omega)

theorem sparse_ok (hn : 0 < N) (hp : 0 < P) (hh : 0 < H) (he : H ≤ N)
    (h : H^d*M ≤ P) (A : Book K N) (hw : Affordable H hn A R)
    (v : Vec K P) (X : Data K H d) (hv : Holds hp M v X) :
    Holds hp M (amplify hn hp H M R d A v) (act (compose (plates H hn A) R) X) :=
  amplify_ok hn hp hh he h A (fun _ e => Nat.mul_le_mul h (hw ⟨_,e⟩)) v X hv

theorem reverse_ok (hn : 0 < N) (hp : 0 < P) (hh : 0 < H) (he : H ≤ N)
    (h : H^d*M ≤ P) (A : Book K N) (hw : Affordable H hn A R) (hr : R ≤ N)
    (v : Vec K P) (X : Data K H d) (hv : Holds hp M v X) :
    Holds hp M (amplify hn hp H M R d (turnBook hn R A) v)
      (act (compose (plates H hn A) R)ᵀ X) := by
  rw [←compose_turn hn H A hr]
  exact amplify_ok hn hp hh he h _ (safe_turn hn H A hr
    (fun _ e => Nat.mul_le_mul h (hw ⟨_,e⟩))) v X hv

def dense (hn : 0 < N) (hp : 0 < P) (H M d : ℕ) (A : Tab K N N) (v : Vec K P) :=
  amplify hn hp H M 1 d (fun _ => A) v

theorem dense_ok (hn : 0 < N) (hp : 0 < P) (hh : 0 < H) (he : H ≤ N)
    (h : H^d*M*H ≤ P) (A : Tab K N N)
    (v : Vec K P) (X : Data K H d) (hv : Holds hp M v X) :
    Holds hp M (dense hn hp H M d A v) (act (square H hn A) X) := by
  have e : compose (plates H hn (fun _ => A)) 1 = square H hn A := by
    simp [compose,plates]
  rw [← e]
  apply amplify_ok hn hp hh he ((Nat.le_mul_of_pos_right _ hh).trans h) _ _ v X hv
  intro i _
  apply (Nat.mul_le_mul_left _ (nz_all _)).trans
  simp only [count,Fintype.card_fin,←mul_assoc]
  exact Nat.mul_le_mul_right _ h

end Power
end WLMI.Design
end

/-! # Preparing transposes and the two dense panels -/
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

def turnTime (m n : ℕ) := 1+n*(4+m*40)

def turnCode : Build K (turn (K:=K) (m:=m) (n:=n)) (turnTime m n) := by
  apply Build.limit
  · unfold turn
    apply Build.table
    apply Build.table
    indexes
  · unfold turnTime; ring_nf; omega

def bookTime (N : ℕ) := 1+N*(50+turnTime N N)

def bookCode (hn : 0 < N) (R : ℕ) :
    Build K (turnBook (K:=K) hn R) (bookTime N) := by
  apply Build.limit
  · exact Build.table ((Build.read (atom .fst)
      (addrC hn (subC (natural (R-1)) (finC (atom .snd))))).seq turnCode)
  · unfold bookTime; ring_nf; omega

abbrev DenseIn (K : Type) (N P : ℕ) := ℕ × ℕ × Tab K N N × Vec K P

def denseCost (d N P : ℕ) := 40+N*15+amplifyCost 1 d N P

def denseCode (hn : 0 < N) (hp : 0 < P) (d : ℕ) :
    Build K (fun z : DenseIn K N P =>
      dense hn hp z.1 z.2.1 d z.2.2.1 z.2.2.2) (denseCost d N P) := by
  apply Build.limit
  · exact ((atom .fst).pair ((atom .snd).proj₁.pair
      ((Build.replicate (n:=N) (atom .snd).proj₂.proj₁).pair
        (atom .snd).proj₂.proj₂))).seq (amplifyCode hn hp 1 d)
  · unfold denseCost; omega

mirror_code WLMI.Design.Power.turnCode
mirror_code WLMI.Design.Power.bookCode
mirror_code WLMI.Design.Power.denseCode

end Power
end WLMI.Design
end

/-! # Elementwise products on exposed and contracted coordinates -/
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

def select (hp : 0 < P) (i j : ℕ) (W : Vec K P) (q : ℕ) :=
  W (addr hp (q%j+j*(q/(i*j))))

def enclosed (hp : 0 < P) (i j : ℕ) (V W : Vec K P) : Vec K P :=
  fun q => V q * select hp i j W q.val

def exposed (hp : 0 < P) (i j : ℕ) (V W : Vec K P) : Vec K P :=
  fun q => V (addr hp (q.val/j)) * select hp i j W q.val

theorem pair_lt {a b : ℕ} (ha : a < i) (hb : b < j) : b+j*a < i*j := by
  rw [mul_comm i]
  exact (Nat.add_lt_add_right hb _).trans_le (by
    rw [add_comm,←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ ha)

theorem pair_mark (a b i j : ℕ) (x : Box H d) :
    mark (i*j) (b+j*a) x = b+j*mark i a x := by unfold mark; ring

theorem addr_val (p : 0 < P) {q : ℕ} (h : q < P) : (addr p q).val = q := by
  simp [addr,h]

theorem select_ok (hp : 0 < P) (W : Vec K P) (Y : Data K H d)
    (hw : Holds hp j W Y) (ha : a < i) (hb : b < j) (x : Box H d) :
    select hp i j W (mark (i*j) (b+j*a) x) = Y b x := by
  unfold select
  rw [mark_div (pair_lt ha hb),pair_mark,copy_mod hb]
  exact hw b hb x

theorem enclosed_ok (hp : 0 < P) (V W : Vec K P) (X Y : Data K H d)
    (hv : Holds hp (i*j) V X) (hw : Holds hp j W Y) (e : H^d*(i*j) ≤ P)
    (ha : a < i) (hb : b < j) (x : Box H d) :
    enclosed hp i j V W (addr hp (j*mark i a x+b)) = X (b+j*a) x * Y b x := by
  rw [add_comm,←pair_mark]
  unfold enclosed
  rw [addr_val hp ((mark_lt (pair_lt ha hb) x).trans_le e),select_ok hp W Y hw ha hb,
    hv _ (pair_lt ha hb)]

theorem exposed_ok (hp : 0 < P) (V W : Vec K P) (X Y : Data K H d)
    (hv : Holds hp i V X) (hw : Holds hp j W Y) (e : H^d*(i*j) ≤ P) :
    Holds hp (i*j) (exposed hp i j V W) (expand j X Y) := by
  intro q hq x
  have hj : 0 < j := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hq
  have ha : q/j < i := Nat.div_lt_of_lt_mul (hq.trans_eq (Nat.mul_comm _ _))
  have hb : q%j < j := Nat.mod_lt _ hj
  have key (a b : ℕ) (ha : a < i) (hb : b < j) :
      exposed hp i j V W (addr hp (mark (i*j) (b+j*a) x)) = expand j X Y (b+j*a) x := by
    unfold exposed expand
    rw [addr_val hp ((mark_lt (pair_lt ha hb) x).trans_le e),select_ok hp W Y hw ha hb,
      pair_mark,copy_div hb,copy_div hb,copy_mod hb,hv _ ha]
  simpa only [Nat.mod_add_div] using key _ _ ha hb

abbrev BothIn (K : Type) (P : ℕ) := ℕ × ℕ × Vec K P × Vec K P

def enclosedCode (hp : 0 < P) :
    Build K (fun z : BothIn K P => enclosed hp z.1 z.2.1 z.2.2.1 z.2.2.2)
      (1+P*200) := by
  apply Build.limit
  · unfold enclosed select
    apply Build.table
    indexes
  · omega

def exposedCode (hp : 0 < P) :
    Build K (fun z : BothIn K P => exposed hp z.1 z.2.1 z.2.2.1 z.2.2.2)
      (1+P*200) := by
  apply Build.limit
  · unfold exposed select
    apply Build.table
    indexes
  · omega

mirror_code WLMI.Design.Power.enclosedCode
mirror_code WLMI.Design.Power.exposedCode

end Power
end WLMI.Design
end

/-! # Summing the common block coordinate with one shared list of ones -/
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

def units (K : Type) [Field K] [DecidableEq K] (P j : ℕ) :=
  make j (fun _ : Fin P => (1 : K))

def columns (P j : ℕ) (l : Row K) : Tasks K P :=
  fun q => (if q.val < P/j then l else [],j*q.val,1)

def togetherVec (hp : 0 < P) (i j : ℕ) (V W : Vec K P) :=
  doTasks hp (enclosed hp i j V W) (columns P j (units K P j))

theorem column_work (K : Type) [Field K] [DecidableEq K]
    (hp : 0 < P) (h : j ≤ P) :
    work (columns P j (units K P j)) ≤ P := by
  have el : (units K P j).length = j := by
    rw [units,make_length hp h]
    simp
  trans ∑ q : Fin P, if q.val < P/j then j else 0
  · unfold work columns
    exact sum_le_sum fun q _ => by split <;> simp [el]
  · rw [cells (fun _ => j) (Nat.div_le_self P j)]
    simpa using Nat.div_mul_le_self P j

theorem together_ok (hp : 0 < P) (V W : Vec K P) (X Y : Data K H d)
    (hv : Holds hp (i*j) V X) (hw : Holds hp j W Y) (e : H^d*(i*j) ≤ P)
    (hj : 0 < j) (hj' : j ≤ P) :
    Holds hp i (togetherVec hp i j V W) (contract j X Y) := by
  intro a ha x
  have eb : H^d*i ≤ P/j := (Nat.le_div_iff_mul_le hj).mpr (by rw [mul_assoc]; exact e)
  have hi := (mark_lt ha x).trans_le eb
  unfold togetherVec
  rw [doTasks_eq _ _ _ (column_work K hp hj')]
  simp only [applyTasks,value,columns,addr_val hp (hi.trans_le (Nat.div_le_self _ _)),
    ite_eq_left hi,units,dot_make hp hj',access,one_mul,contract]
  apply sum_congr rfl
  intro b _
  exact enclosed_ok hp V W X Y hv hw e ha b.isLt x

def unitCode (P : ℕ) :
    Build K (fun j : ℕ => units K P j) (10+P*110) := by
  apply Build.limit
  · exact ((atom .copy).pair (Build.table (atom .kone))).seq (makeCode (N:=P))
  · omega

def columnsCode (P : ℕ) :
    Build K (fun z : ℕ × Row K => columns P z.1 z.2) (1+P*100) := by
  apply Build.limit
  · unfold columns
    apply Build.table
    exact Build.pair
      (Build.cond (lessC (finC (atom .snd)) (divC (natural P) (atom .fst).proj₁))
        (atom .fst).proj₂ (atom .emptyList))
      ((mulC (atom .fst).proj₁ (finC (atom .snd))).pair (atom .oneNat))
  · norm_num; ring_nf; omega

def togetherCode (hp : 0 < P) :
    Build K (fun z : BothIn K P => togetherVec hp z.1 z.2.1 z.2.2.1 z.2.2.2)
      (50+P*900) := by
  apply Build.limit
  · exact ((enclosedCode hp).pair
      (((atom .snd).proj₁.pair ((atom .snd).proj₁.seq (unitCode P))).seq
        (columnsCode P))).seq (tasksCode hp)
  · omega

mirror_code WLMI.Design.Power.unitCode
mirror_code WLMI.Design.Power.columnsCode
mirror_code WLMI.Design.Power.togetherCode

end Power
end WLMI.Design
end

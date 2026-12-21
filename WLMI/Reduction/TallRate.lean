import WLMI.Uniformity.TwinWide
import WLMI.Trials.WrapSolver

/-!
# Compressing many rows to a square matrix

At every step the new n by n summary has exactly the same linear
relations among the n columns as all rows seen so far.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Tall
open Function Finset Model Model.Build Gauss
variable {K : Type} [Field K] {r n m b a v t d u : ℕ}

variable {J : Type} [Fintype J] {f : J → Fin n} {c : J → K}

def silent (A : Tab K r n) (f : J → Fin n) (c : J → K) : Prop :=
  ∀ i, ∑ j, c j * A i (f j) = 0

theorem left_mul {A : Mat K r n} (B : Mat K m r) (h : silent A f c) : silent (B*A) f c := by
  intro i
  simp only [Matrix.mul_apply,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun k _ => by
    simp_rw [mul_left_comm (c _) (B i k),← mul_sum,h k,mul_zero]

theorem retract {A : Mat K r n} {B : Mat K n r} (h : Full A B) :
    silent (B*A) f c ↔ silent A f c := by
  constructor
  · intro he
    have hh := left_mul A he
    rwa [← sub_eq_zero.mp h.done] at hh
  exact left_mul B

theorem stack {A : Tab K r n} {B : Tab K m n} :
    silent (Half.join A B) f c ↔ silent A f c ∧ silent B f c := by
  constructor
  · exact fun h => ⟨fun i => by simpa using h (Fin.castAdd m i),
      fun j => by simpa using h (Fin.natAdd r j)⟩
  rintro ⟨ha,hb⟩ i
  rcases finSumFinEquiv.surjective i with ⟨i|j,rfl⟩
  · simpa using ha i
  · simpa using hb j

def blocks (r n : ℕ) := r/n + 1

def piece (A : Tab K r n) (i : Fin (blocks r n)) : Tab K n n :=
  fun j => ((MM.inside r (i.val*n+j.val)).map A).getD 0

theorem piece_iff (hn : 0 < n) (A : Tab K r n) :
    (∀ i, silent (piece A i) f c) ↔ silent A f c := by
  constructor
  · intro he i
    let j : Fin (blocks r n) := ⟨i.val/n,Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
    let k : Fin n := ⟨i.val % n,Nat.mod_lt _ hn⟩
    have heq : j.val*n+k.val = i.val := by
      dsimp only [j,k]; rw [mul_comm,add_comm,Nat.mod_add_div]
    simpa only [piece,heq,MM.inside,dite_eq_left i.isLt,Option.map_some,Option.getD_some] using he j k
  · intro he i j
    unfold piece MM.inside
    split
    · exact he _
    · simp

variable [DecidableEq K] (E : Rect K (n+n) n a)

def squeeze (A : Mat K (n+n) n) : Sq K n := E.inv A * A
def appendRows (A : Tab K r n) (i : Fin (blocks r n)) (P : Tab K n n) : Tab K n n :=
  squeeze E (Matrix.of (Half.join P (piece A i)))

def summary (A : Tab K r n) : Tab K n n :=
  (List.finRange (blocks r n)).foldr (appendRows E A) 0

theorem fold_iff (A : Tab K r n) (w : List (Fin (blocks r n))) :
    silent (w.foldr (appendRows E A) 0) f c ↔ ∀ i ∈ w, silent (piece A i) f c := by
  induction w with
  | nil => simp [silent]
  | cons i w ih =>
    rw [List.foldr_cons,appendRows,squeeze,retract (E.spec _)]
    change silent (Half.join _ _) f c ↔ _
    rw [stack,ih]
    simp [and_comm]

theorem summary_indep (hn : 0 < n) (A : Tab K r n) (s : Finset (Fin n)) :
    Indep (summary E A) s ↔ Indep A s := by
  rw [Indep.test,Indep.test]
  have h (v : s → K) : silent (summary E A) Subtype.val v ↔ silent A Subtype.val v := by
    rw [summary,fold_iff,← piece_iff hn A]
    simp
  exact forall_congr' fun v => imp_congr (h v) Iff.rfl

end WLMI.Tall
end

/-! # Reading the blocks, reducing the rows and restoring labels -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Tall
open Function Finset Model Model.Build Gauss
variable {K : Type} [Field K] {r n m b a v t d u : ℕ}

variable [DecidableEq K]
variable (E : Rect K (n+n) n a) (M : MM.Product K n n (n+n) b)

def squeezeCode (M : MM.Product K n n (n+n) b) :
    Build K (squeeze E) (a+2+1+b) :=
  (pair E.code (atom .copy)).seq M

def pieceCode :
    Build K (fun z : Tab K r n × Fin (blocks r n) => piece z.1 z.2) (100*(n+1)^2) := by
  apply Build.limit
  · apply table
    unfold piece
    apply getD
    · apply mapO
      · exact (nadd ((pair ((atom .fst).proj₂.seq (atom .val)) (natural n)).seq (atom .nmul))
          ((atom .snd).seq (atom .val))).seq (atom (.inside r))
      · exact Build.read (atom .fst).proj₁.proj₁ (atom .snd)
    · exact Half.zeros
  · norm_num; rw [max_def]; split <;> ring_nf <;> omega

def stepCode :
    Build K (fun z : Tab K r n × Fin (blocks r n) × Tab K n n => appendRows E z.1 z.2.1 z.2.2)
      (300*(n+1)^2+a+b) := by
  apply Build.limit
  · exact (Half.combine (atom .snd).proj₂
      ((pair (atom .fst) (atom .snd).proj₁).seq pieceCode)).seq (squeezeCode E M)
  · ring_nf; omega

def fee (r n a b : ℕ) := 2000*(blocks r n)*(n+1)^2+2*(blocks r n)*(a+b)

def summaryCode :
    Build K (summary (r:=r) E) (fee r n a b) := by
  apply Build.limit
  · exact Build.fold (g:=appendRows E) Gauss.zeroCode (stepCode E M)
  · unfold fee blocks; ring_nf; omega

def inputs (x : Input K r n) : Input K n n :=
  (summary E x.1,summary E x.2.1,x.2.2)

def inputsCode :
    Build K (inputs (r:=r) E) (2*fee r n a b+40) := by
  apply Build.limit
  · exact pair ((atom .fst).seq (summaryCode E M))
      (pair ((atom .snd).proj₁.seq (summaryCode E M)) (atom .snd).proj₂)
  · omega

def extra (r : ℕ) (x : Lab n n) : Lab r n :=
  fun i => ((MM.inside n i.val).map x).getD none

def extraCode (r : ℕ) : Build K (@extra n r) (100*(r+1)) := by
  apply Build.limit
  · apply table
    unfold extra
    apply getD
    · apply mapO
      · exact MM.indexTest r n (atom .snd)
      · exact Build.read (atom .fst).proj₁ (atom .snd)
    · exact atom .nil
  · norm_num; omega

def outputs (r : ℕ) (x : Output n n) : Output r n :=
  (none,extra r x.2.1,extra r x.2.2)

def outputsCode (r : ℕ) : Build K (@outputs n r) (300*(r+1)) := by
  apply Build.limit
  · exact pair (atom .nil) (pair ((atom .snd).proj₁.seq (extraCode r))
      ((atom .snd).proj₂.seq (extraCode r)))
  · omega

mirror_code WLMI.Tall.squeezeCode
mirror_code WLMI.Tall.pieceCode
mirror_code WLMI.Tall.stepCode
mirror_code WLMI.Tall.summaryCode
mirror_code WLMI.Tall.inputsCode
mirror_code WLMI.Tall.extraCode
mirror_code WLMI.Tall.outputsCode

end WLMI.Tall
end

/-! # Reduction from taller inputs, with an unchanged source of randomness -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Tall
open Function Finset Model Model.Build Gauss
variable {K : Type} [Field K] {r n m b a v t d u : ℕ}

open LV WLMI.Uniform

theorem extra_picked (h : n ≤ r) (x : Lab n n) : picked (extra r x) = picked x := by
  ext e; rw [mem_picked,mem_picked]
  constructor
  · rintro ⟨i,hi⟩
    unfold extra MM.inside at hi
    split at hi
    · exact ⟨_,hi⟩
    · contradiction
  · rintro ⟨i,hi⟩
    exact ⟨Fin.castLE h i,by simp [extra,MM.inside,hi]⟩

variable [DecidableEq K]

theorem liftAnswer (E : Rect K (n+n) n a) (hn : 0 < n) (hr : n < r)
    {x : Input K r n} {y : Output n n} (h : Correct (inputs E x) y) :
    Correct x (outputs r y) := by
  refine ⟨?_,?_⟩
  · change ¬ ∃ s, Basis x.1 x.2.1 s
    rintro ⟨s,hs⟩
    have := (basis_iff.mp hs).2
    have ha : #s ≤ n := by simpa using card_le_univ s
    omega
  · have he : Largest (inputs E x).1 (inputs E x).2.1 x.2.2 (picked y.2.1) ∧
        FreeBest (inputs E x).1 (inputs E x).2.1 x.2.2 (picked y.2.2) := h.2
    simpa only [inputs,outputs,extra_picked hr.le,Largest,Best,FreeBest,Common,summary_indep E hn]
      using he

def sqPrice (Q : MM.Square) (n : ℕ) := MM.sqFactor Q * (n+n) * (n+n) * MM.root (n+n)

def overhead (Q : MM.Square) (r n : ℕ) :=
  2*fee r n (Rapid.reduction Q (n+n)) (sqPrice Q n)+40+300*(r+1)+3

def reduceCode (Q : MM.Square) (hn : 0 < n) :=
  @inputsCode K _ r n (sqPrice Q n) (Rapid.reduction Q (n+n)) _
    (Gauss.fast (a:=2) (d:=1) Q (by decide) (by omega) le_rfl (by omega))
    (MM.square Q (by omega) (by omega) (by omega) le_rfl)

mirror_code WLMI.Tall.reduceCode

def surround (r : ℕ) (Q : MM.Square) (hn : 0 < n) (s : Shape) : Shape :=
  frame (Twin.tree (reduceCode (K:=ℚ) (r:=r) Q hn).program)
    (Twin.tree (outputsCode (K:=ℚ) (n:=n) r).program) s

theorem reduce {s : Shape} (Q : MM.Square) (hn : 0 < n) (hr : n < r) (h : Implements s n n t d) :
    Implements (surround r Q hn s) r n (t+overhead Q r n) (d+overhead Q r n) := by
  let c := fun o : Twin.World => reduceCode (K:=o.El) (r:=r) Q hn
  let e := fun o : Twin.World => outputsCode (K:=o.El) (n:=n) r
  have hc : coherent% c := by unfold c; together []
  have he : coherent% e := by unfold e; together []
  let o := Twin.world ℚ
  intro T _ _
  change ∃ (Ω : Type) (p : Solver T r n Ω), Twin.code p = frame (Twin.tree (c o).program) (Twin.tree (e o).program) s ∧ Twin.WellTyped p ∧ ∀ x, Checked p x (t+overhead Q r n) (d+overhead Q r n)
  obtain ⟨Ω,p,hp,⟨W,hw,hu⟩,hx⟩ := h T
  let j := Twin.world T
  refine ⟨Ω,wrap (c j) (e j) p,?_,⟨W,hw,?_⟩,fun x => ?_⟩
  · rw [wrap_shape,hp,(hc j o (Twin.base fun _ _ => True)).same,(he j o (Twin.base fun _ _ => True)).same]
  · have ai := hc j j (Twin.base (@Eq T))
    have ao := he j j (Twin.base (@Eq T))
    exact .seq (.pair (.seq (.atom .fst) ai) (.atom .snd)) (.seq hu ao)
  · exact wrap_ok (c j) (e j) p x (hx _) (fun _ => liftAnswer _ hn hr)

end WLMI.Tall
end

/-! # Summing the costs of row blocks -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Tall
open Function Finset Model Model.Build Gauss
variable {K : Type} [Field K] {r n m b a v t d u : ℕ}

open LV MM
variable (Q : MM.Square)

theorem blocks_mul (h : n ≤ r) : blocks r n * n ≤ 2*r := by
  unfold blocks
  rw [Nat.succ_mul]
  have := Nat.div_mul_le_self r n; omega

theorem root_le (h : n ≤ r) : MM.root n ≤ MM.root r :=
  Nat.succ_le_succ (Nat.sqrt_le_sqrt h)

theorem root_twice (h : n ≤ r) : MM.root (n+n) ≤ 2*MM.root r := by
  apply Nat.succ_le_of_lt
  rw [Nat.sqrt_lt]
  have hp : 0 < MM.root r := Nat.succ_pos _
  have := root_sq r
  nlinarith

theorem log_twice (hr : 0 < r) (h : n ≤ r) : logR (n+n)+1 ≤ 3*logR r := by
  have hl := log_pos hr
  have hp : logR (n+n) ≤ logR r + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ]
    have hq : 2*r ≤ 2^logR r := Nat.le_pow_clog (by decide) _
    omega
  omega

def factor (Q : Square) := 24*(17000+192*sqFactor Q) + 8*sqFactor Q

theorem per_block (hn : 0 < n) (h : n ≤ r) :
    Rapid.reduction Q (n+n)+sqPrice Q n ≤ factor Q*(n*n*MM.root r*logR r) := by
  have hl := log_twice (hn.trans_le h) h
  have hs := root_twice h
  have ho := log_pos (hn.trans_le h)
  calc
    _ ≤ (17000+192*sqFactor Q)*((n+n)*(n+n)*(2*MM.root r)*(3*logR r)) +
        sqFactor Q*(n+n)*(n+n)*(2*MM.root r)*logR r := by
      apply Nat.add_le_add
      · apply (Rapid.reduction_le Q (by omega : 0 < n+n) le_rfl).trans
        unfold Rapid.small; gcongr
      · unfold sqPrice
        apply le_trans _ (Nat.le_mul_of_pos_right _ ho)
        gcongr
    _ = _ := by unfold factor; ring

def amount (Q : Square) := 33000+8*factor Q

theorem overhead_bound (hn : 0 < n) (h : n ≤ r) :
    overhead Q r n ≤ budget (amount Q) 1 n r := by
  let v := n*r*MM.root r*logR r
  have hv : n*r ≤ v := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (log_pos (hn.trans_le h)))
  have hb := blocks_mul h
  have he : blocks r n * (n+1)^2 ≤ 8*v := by
    calc
      _ ≤ blocks r n * (2*n)^2 := by gcongr; omega
      _ = 4*n*(blocks r n*n) := by ring
      _ ≤ 4*n*(2*r) := by gcongr
      _ = 8*(n*r) := by ring
      _ ≤ 8*v := Nat.mul_le_mul_left _ hv
  have hf : blocks r n*(Rapid.reduction Q (n+n)+sqPrice Q n) ≤ 2*factor Q*v := by
    calc
      _ ≤ blocks r n*(factor Q*(n*n*MM.root r*logR r)) :=
        Nat.mul_le_mul_left _ (per_block Q hn h)
      _ = blocks r n*n*(factor Q*(n*MM.root r*logR r)) := by ring
      _ ≤ 2*r*(factor Q*(n*MM.root r*logR r)) := by gcongr
      _ = _ := by unfold v; ring
  have hr : r ≤ v := (Nat.le_mul_of_pos_left _ hn).trans hv
  have hu : budget (amount Q) 1 n r = 33000*v+8*factor Q*v := by unfold amount v budget; ring
  rw [mul_assoc 2] at hf
  rw [hu]
  unfold overhead fee
  rw [mul_assoc 2000,mul_assoc 2 (blocks r n),mul_assoc 8]
  omega

end WLMI.Tall
end

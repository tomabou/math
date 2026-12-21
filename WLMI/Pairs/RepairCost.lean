import WLMI.Language.ColorCost

/-! # Input and output of a paired integer problem -/
noncomputable section
namespace WLMI.Flag
open Model Model.Build Layer
variable {K X : Type} [Field K] [DecidableEq K] {n k : ℕ}

def decodeCode : Build K (@decode n) (1000*(n+1)^2) := by
  apply Build.limit
  · unfold decode
    apply table
    chrom
  · norm_num; ring_nf; omega

def siteCode : Build K (@site n) (3000*(n+1)^2) := by
  apply Build.limit
  · unfold site pick decode
    apply table
    chrom
  · norm_num; ring_nf; omega

def priceCode : Build K (fun z : Wt n × Wt n × Slots n => prices z.1 z.2.1 z.2.2)
    (4000*(n+1)^2) := by
  apply Build.limit
  · apply share (f:=fun z : Wt n × Wt n × Slots n => site z.2.2)
      (g:=fun z t e => red z.1 e - z.2.1 (t e.1))
    · exact ((atom .snd).proj₂).seq siteCode
    · apply colorTable
      unfold red
      chrom
  · norm_num; ring_nf; omega

abbrev StageIn (K : Type) (n : ℕ) := Wt n × ℝ × Stage K n (n+n)
def finalCode : Build K (fun z : StageIn K n => finalPair z.1 z.2.1 z.2.2)
    (7000*(n+1)^2) := by
  apply Build.limit
  · unfold finalPair
    apply pair
    · apply Build.seq (q:=decodeCode) (f:=fun z : StageIn K n => z.2.2.2.2.tab.2.2)
      unfold Config.tab; chrom
    · apply Build.seq (q:=priceCode) (f:=fun z : StageIn K n =>
        (z.1,(fun i => z.2.1*z.2.2.2.2.Y i),z.2.2.2.2.tab.2.2))
      unfold Config.Y Config.tab
      apply pair
      · chrom
      · apply pair
        · apply table; chrom
        · chrom
  · norm_num; ring_nf; omega

def frontCode : Build K (fun A : Rep K (Fin n) => front A) (600*(n+1)^2) := by
  apply Build.limit
  · unfold front
    apply table; apply table; chrom
  · ring_nf; omega

def partitionCode : Build K (fun _ : X => partition K n) (600*(n+1)^2) := by
  apply Build.limit
  · unfold partition
    apply table; apply table; chrom
  · norm_num; ring_nf; omega

def coloredCode : Build K (@colored n) (600*(n+1)) := by
  apply Build.limit
  · unfold colored red
    apply table; chrom
  · norm_num; ring_nf; omega

def powerOfTwo (k : ℕ) : Build K (fun _ : X => (2:ℝ)^k) (2+20*k) := by
  induction k with
  | zero => simpa only [pow_zero,mul_zero,add_zero] using
      (atom (.one (X:=X)) (K:=K))
  | succ k ih =>
    apply Build.limit
    · refine (ih.seq (radd (atom .copy) (atom .copy))).equal ?_
      intro x; rw [pow_succ]; ring
    · omega

abbrev Send (K : Type) (n : ℕ) := Rep K (Fin n) × Wt n × ℝ
def send (k : ℕ) (z : Send K n) : Signed K n (n+n) :=
  (2^k*z.2.2,front z.1,partition K n,colored z.2.1)

def sendCode (k : ℕ) : Build K (@send K _ n k) (3000*(n+1)^2+20*k) := by
  apply Build.limit
  · unfold send
    apply pair
    · exact rt (powerOfTwo k) (atom .snd).proj₂
    · apply pair
      · exact (atom .fst).seq frontCode
      · exact pair partitionCode ((atom .snd).proj₁.seq coloredCode)
  · ring_nf; omega

end WLMI.Flag
end

/-! # Linear scans of the colors -/
noncomputable section
namespace WLMI.Flag
open Finset Function Model Model.Build
variable {K X : Type} [Field K] [DecidableEq K] {n a b : ℕ}

def sequence (n : ℕ) : Fin (n+n) ≃ Color (Fin n) :=
  ⟨untag,tag,tag_read,read_tag⟩

def countC (h : Color (Fin n) → Bool) : ℝ :=
  sumRange fun j => if h (untag j) then (1:ℝ) else 0

theorem countC_eq (h : Color (Fin n) → Bool) {P : Color (Fin n) → Prop} [DecidablePred P]
    (he : ∀ e, h e = true ↔ P e) : countC h = (univ.filter P).card := by
  rw [countC,sumRange_eq]
  have ht := Equiv.sum_comp (sequence n) (fun i => if h i then (1:ℝ) else 0)
  exact ht.trans (by simp_rw [he]; rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one])

def sumScan {f : X → Wt n}
    (p : Build K (fun z : X × Fin n => f z.1 z.2) a) :
    Build K (fun x => sumRange (f x)) (3+n*(a+20)) := by
  apply Build.limit
  · unfold sumRange
    apply fold (g := fun x i y => f x i + y) (atom .zero)
    exact radd (((atom .fst).pair (atom .snd).proj₁).seq p) (atom .snd).proj₂
  · ring_nf; omega

def countCode {f : X → Color (Fin n) → Bool}
    (p : Build K (fun z : X × Color (Fin n) => f z.1 z.2) a) :
    Build K (fun x => countC (f x)) (10+(n+n)*(a+100)) := by
  apply Build.limit
  · unfold countC
    apply sumScan
    exact branch (((atom .fst).pair (untagC (atom .snd))).seq p) (atom .one) (atom .zero)
  · norm_num; ring_nf; omega

def everyC (h : Color (Fin n) → Bool) :=
  Reduce.every fun j => h (untag j)

theorem everyC_iff (h : Color (Fin n) → Bool) : everyC h = true ↔ ∀ i, h i = true := by
  rw [everyC,Reduce.every_true]
  exact ⟨fun ht i => by simpa using ht (tag i),fun ht j => ht _⟩

def everyCost {f : X → Color (Fin n) → Bool}
    (p : Build K (fun z : X × Color (Fin n) => f z.1 z.2) a) :
    Build K (fun x => everyC (f x)) (10+(n+n)*(a+100)) := by
  apply Build.limit
  · unfold everyC
    apply Reduce.everyCode
    exact ((atom .fst).pair (untagC (atom .snd))).seq p
  · ring_nf; omega

def seek (z : Paint (Fin n)) (h : Color (Fin n) → Bool) :=
  scan fun j : Fin (n+n) => if h (untag j) then
    Option.some (price (-z (untag j)), untag j) else none
def high (z : Paint (Fin n)) (h : Color (Fin n) → Bool) :=
  ((seek z h).map fun t => -real t.1).getD 0

theorem high_mem {h : Color (Fin n) → Bool} {z : Paint (Fin n)} {t}
    (hs : seek z h = Option.some t) : h t.2 = true ∧ -real t.1 = z t.2 := by
  obtain ⟨j,hj⟩ := scan_mem hs
  split at hj
  · rename_i he
    obtain rfl := Option.some.inj hj
    simpa using he
  · contradiction

theorem high_ge {h : Color (Fin n) → Bool} (z : Paint (Fin n)) {e} (he : h e = true) :
    z e ≤ high z h := by
  let f := fun j : Fin (n+n) => if h (untag j) then
    Option.some (price (-z (untag j)),untag j) else none
  obtain ⟨u,hu,hl⟩ := scan_le (f:=f) (i:=tag e) (z:=(price (-z e),e))
    (by simp [f,he])
  have hv : seek z h = Option.some u := hu
  rw [high,hv]
  have hb : real u.1 ≤ -z e := real_mono hl
  change z e ≤ -real u.1
  linarith

theorem high_point (h : Color (Fin n) → Bool) (z : Paint (Fin n)) {e} (he : h e = true) :
    ∃ i, h i = true ∧ high z h = z i := by
  cases hs : seek z h with
  | none =>
    obtain ⟨v,hv,_⟩ := scan_le (f:=fun j : Fin (n+n) => if h (untag j) then
        Option.some (price (-z (untag j)),untag j) else none)
      (i:=tag e) (z:=(price (-z e),e)) (by simp [he])
    cases hs.symm.trans hv
  | some t =>
    rw [high,hs]
    exact ⟨t.2,high_mem hs⟩

theorem high_top (h : Color (Fin n) → Bool) (z : Paint (Fin n))
    {P : Color (Fin n) → Prop} (hp : ∀ i, h i = true ↔ P i) :
    max 0 (high z h) = top P z := by
  apply le_antisymm
  · apply max_le (top_nonneg _ _)
    unfold high
    cases hs : seek z h with
    | none => exact top_nonneg _ _
    | some t =>
      exact (high_mem hs).2.trans_le (below_top ((hp _).mp (high_mem hs).1) _)
  · exact top_le (le_max_left _ _) fun e he =>
      (high_ge z ((hp _).mpr he)).trans (le_max_right _ _)

def highCode {f : X → Paint (Fin n)} {g : X → Color (Fin n) → Bool}
    (p : Build K (fun z : X × Color (Fin n) => f z.1 z.2) a)
    (q : Build K (fun z : X × Color (Fin n) => g z.1 z.2) b) :
    Build K (fun x => high (f x) (g x)) (100+(n+n)*(a+b+300)) := by
  apply Build.limit
  · unfold high seek
    apply getD
    · apply mapO
      · apply scanCode
        apply Build.branch
        · exact ((atom .fst).pair (untagC (atom .snd))).seq q
        · exact Build.some (pair (pricing (rn (((atom .fst).pair (untagC (atom .snd))).seq p)))
            (untagC (atom .snd)))
        · exact atom .nil
      · chrom
    · exact atom .zero
  · repeat rw [max_eq_left (by omega)]
    norm_num; ring_nf; omega

end WLMI.Flag
end

/-! # Computing both the order and the representative of each price group -/
noncomputable section
namespace WLMI.Flag
open Finset Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

abbrev Mark (n : ℕ) := Color (Fin n) → Bool

def boundaries (z : Paint (Fin n)) (L : ℝ) : Mark n :=
  fun e => everyC fun f => if z f < z e then decide (z f + L < z e) else true

def before (z : Paint (Fin n)) (b : Mark n) (e f : Color (Fin n)) :=
  b f && decide (z f ≤ z e)

theorem before_iff (z : Paint (Fin n)) (L : ℝ) (e f : Color (Fin n)) :
    before z (boundaries z L) e f = true ↔ f ∈ heads z L e := by
  simp only [before,Bool.and_eq_true,decide_eq_true_eq,head_mem,boundaries,everyC_iff,groupHead]
  apply and_congr_left
  intro _
  constructor
  · intro h i hi; simpa [hi] using h i
  · intro h i; split
    · exact decide_eq_true (h i (by assumption))
    · rfl

def record (z : Paint (Fin n)) (b : Mark n) :=
  ((fun e => countC (before z b e)),fun e => high z (before z b e))

theorem record_eq (z : Paint (Fin n)) (L : ℝ) :
    record z (boundaries z L) = (height z L,base z L) := by
  classical
  refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
  · have hh := countC_eq (before z (boundaries z L) e) (P:=fun f => f ∈ heads z L e)
      (before_iff _ _ _)
    rw [show (univ.filter fun f => f ∈ heads z L e) = heads z L e by ext; simp] at hh
    exact hh
  · let b := before z (boundaries z L) e
    change high z b = base z L e
    rw [base]
    split
    · rename_i hn
      obtain ⟨i,hi⟩ := hn
      obtain ⟨j,hj,hj'⟩ := high_point b z ((before_iff z L e i).mpr hi)
      apply le_antisymm
      · exact hj'.trans_le (le_max' _ _
          (mem_image.mpr ⟨j,(before_iff z L e j).mp hj,rfl⟩))
      · apply max'_le
        intro x hx
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
        exact high_ge z ((before_iff z L e k).mpr hk)
    · rename_i hn
      unfold high
      cases hs : seek z b with
      | none => rfl
      | some t => exact False.elim (hn ⟨t.2,(before_iff z L e t.2).mp (high_mem hs).1⟩)

def boundariesCode :
    Build K (fun z : Paint (Fin n) × ℝ => boundaries z.1 z.2) (10000*(n+1)^2) := by
  apply Build.limit
  · unfold boundaries
    apply colorTable
    apply everyCost
    chrom
  · norm_num; ring_nf; omega

def recordCode : Build K (fun z : Paint (Fin n) × Mark n => record z.1 z.2)
    (20000*(n+1)^2) := by
  apply Build.limit
  · unfold record before
    apply pair
    · apply colorTable
      apply countCode
      chrom
    · apply colorTable
      apply highCode (f:=fun z : (Paint (Fin n) × Mark n) × Color (Fin n) => z.1.1)
      · chrom
      · chrom
  · norm_num; ring_nf; omega

def groupCode : Build K (fun z : Paint (Fin n) × ℝ => (height z.1 z.2,base z.1 z.2))
    (40000*(n+1)^2) := by
  apply Build.limit
  · exact (((atom .fst).pair boundariesCode).seq recordCode).equal fun z => record_eq _ _
  · ring_nf; omega

/-- Compress the lexicographic order again, before the next split. -/
def lex (p q : Paint (Fin n)) : Paint (Fin n) := fun e =>
  countC fun f => if p f < p e then true else decide (p f = p e) && decide (q f ≤ q e)

def precedes (p q : Paint (Fin n)) (f e : Color (Fin n)) :=
  p f < p e ∨ p f = p e ∧ q f ≤ q e

theorem lex_eq (p q : Paint (Fin n)) (e : Color (Fin n)) :
    lex p q e = (↑(univ.filter (fun f => p f < p e ∨ p f = p e ∧ q f ≤ q e)).card : ℝ) := by
  apply countC_eq
  intro f
  split <;> simp [*]

theorem lex_order (p q : Paint (Fin n)) : Combine p q (lex p q) := by
  refine ⟨fun i j => ?_⟩
  rw [lex_eq,lex_eq,Nat.cast_le]
  constructor
  · intro h
    by_contra hn
    refine (Nat.not_lt.mpr h) (card_lt_card ?_)
    refine ⟨?_,fun hg => hn (mem_filter.mp (hg (mem_filter.mpr ⟨mem_univ i,
      .inr ⟨rfl,le_rfl⟩⟩))).2⟩
    intro k hk
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have he := (mem_filter.mp hk).2
    grind
  · intro h
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,by have := (mem_filter.mp hk).2; grind⟩

def lexCode : Build K (fun z : Paint (Fin n) × Paint (Fin n) => lex z.1 z.2)
    (25000*(n+1)^2) := by
  apply Build.limit
  · unfold lex
    apply colorTable
    apply countCode
    chrom
  · norm_num; ring_nf; omega

end WLMI.Flag
end

/-! # Computing the backward correction using a normalized dictionary -/
noncomputable section
namespace WLMI.Flag
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}
abbrev Colors (n : ℕ) := Choice (Fin n)
abbrev Price (n : ℕ) := Paint (Fin n)
abbrev Family (K : Type) (n : ℕ) := Rep K (Fin n)
abbrev Network (n : ℕ) := Colors n × Price n × Price n × ℝ × ℝ × Adj n
abbrev Fix (n : ℕ) := Price n × Network n

def paths (y : Network n) :=
  length y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2

def pathCode : Build K (@paths n) (5000*(n+1)^2) := by
  apply Build.limit
  · unfold paths length
    apply table; apply table
    apply Build.branch
    · chrom
    · apply Build.some
      unfold slack Goal pick alt
      chrom
    · exact atom .nil
  · norm_num; ring_nf; omega

def fixPrices (y : Fix n) :=
  repair y.2.1 y.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2

def fixCode : Build K (@fixPrices n) (10000*(n+1)^2) := by
  apply Build.limit
  · apply share (f:=fun y : Fix n => Damp.limit (paths y.2) (seed y.2.1 y.1 y.2.2.1))
      (g:=fun y d => adjustZ y.2.2.1 d)
    · apply Build.seq (q:=Damp.limitCode) (f:=fun y : Fix n =>
        (paths y.2,seed y.2.1 y.1 y.2.2.1))
      apply pair
      · exact (atom .snd).seq pathCode
      · unfold seed pick
        apply table; chrom
    · unfold adjustZ
      apply colorTable
      chrom
  · norm_num; ring_nf; omega

def adjacent (D : Family K n) (a : Colors n) : Adj n :=
  fun i j => if D i (alt a j) = 0 then false else true

def adjacentCode : Build K (fun z : Family K n × Colors n => adjacent z.1 z.2)
    (500*(n+1)^2) := by
  apply Build.limit
  · unfold adjacent alt
    apply table; apply table
    chrom
  · norm_num; ring_nf; omega

theorem displayed {D : Family K n} {a : Colors n} (ha : law D (pick a)) :
    Displays (law D) a (adjacent (chart D (pick a)) a) := by
  intro i j
  unfold adjacent Arc law
  rw [← exchange ha]
  split <;> simp [*]

def changeColor (a : Colors n) (p z : Price n) (C E : ℝ) :=
  polish p z a C E (offset p z C)

def offsetCode : Build K (fun y : Price n × Price n × ℝ => offset y.1 y.2.1 y.2.2)
    (5000*(n+1)) := by
  apply Build.limit
  · let f := fun y : Price n × Price n × ℝ => high
      (fun i => y.2.2*y.1 i-y.2.1 i) (fun _ => true)
    apply Build.equal (f:=fun y : Price n × Price n × ℝ => if 0 ≤ f y then f y else 0)
    · apply share (f:=f) (g:=fun _ t => if 0 ≤ t then t else 0)
      · unfold f
        apply highCode <;> chrom
      · chrom
    · intro y
      exact (max_def _ _).symm.trans (high_top _ _ (P:=fun _ => True) (fun _ => by simp))
  · norm_num; ring_nf; omega

abbrev Retouch (n : ℕ) := Colors n × Price n × Price n × ℝ × ℝ

def touchCode : Build K (fun y : Retouch n =>
    changeColor y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (8000*(n+1)) := by
  apply Build.limit
  · apply share (f:=fun y : Retouch n => offset y.2.1 y.2.2.1 y.2.2.2.1)
      (g:=fun y B => polish y.2.1 y.2.2.1 y.1 y.2.2.2.1 y.2.2.2.2 B)
    · apply Build.seq (q:=offsetCode) (f:=fun y : Retouch n =>
        (y.2.1,y.2.2.1,y.2.2.2.1)); chrom
    · unfold polish
      apply colorTable; chrom
  · norm_num; ring_nf; omega

end WLMI.Flag
end

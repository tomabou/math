import WLMI.Blocking.ClassMark

/-! # Finding all price gaps by two lower-bound searches per endpoint -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Model Model.Build WLMI.Flag WLMI.Ordering
variable {K X : Type} [Field K] [DecidableEq K] {n m r a b t h l J : ℕ}
  {z : Price n} {L : ℝ} {e i : Hue n}

def beforeSize (z : Price n) (x : ℝ) := #(univ.filter fun i => z i < x)
def gap (z : Price n) (w : ℝ) (e : Hue n) :=
  decide (beforeSize z (z e) = beforeSize z (min (z e) (z e-w)))

theorem gap_iff : gap z L e = true ↔ groupHead z L e := by
  unfold gap beforeSize
  rw [decide_eq_true_eq]
  have hs : (univ.filter (fun i => z i < min (z e) (z e-L))) ⊆
      univ.filter (fun i => z i < z e) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le (min_le_left _ _)⟩
  constructor
  · intro h j hj
    have he := eq_of_subset_of_card_le hs h.le
    have hh : j ∈ univ.filter (fun i => z i < min (z e) (z e-L)) :=
      he.symm ▸ mem_filter.mpr ⟨mem_univ _,hj⟩
    exact lt_sub_iff_add_lt.mp (lt_min_iff.mp (mem_filter.mp hh).2).2
  · intro h
    refine congrArg card (Subset.antisymm ?_ hs)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,lt_min (mem_filter.mp hi).2
      (lt_sub_iff_add_lt.mpr (h _ (mem_filter.mp hi).2))⟩

theorem gap_eq (z : Price n) (L : ℝ) : gap z L = boundaries z L := by
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [gap_iff]
  simp [boundaries,everyC_iff,groupHead,imp_iff_not_or]

def strict (z : Price n) (v : ListOf n) (x : ℝ) (i : Fin (n+n)) := decide (z (v i) < x)
def less (z : Price n) (v : ListOf n) (x : ℝ) :=
  Bisect.lower (strict z v x) (levels (n+n))

theorem less_ok (K : Type) [Field K] [DecidableEq K] (hn : 0 < n)
    (z : Price n) (x : ℝ) :
    less z (order K hn (z,z)) x = beforeSize z x := by
  have hb : beforeSize z x ≤ n+n :=
    (card_le_univ _).trans_eq (by simp [Color,mul_two])
  apply Bisect.lower_ok hb _ (Nat.le_pow_clog (by decide) _)
  intro i; unfold strict
  rw [decide_eq_true_eq]
  exact pref K hn (z,z) (fun i => z i < x) (by unfold precedes; grind) i

def lessCode : Build K (fun z : Price n × ListOf n × ℝ => less z.1 z.2.1 z.2.2)
    (7+(levels (n+n)+1)*200) := by
  refine Bisect.code (a:=100) (F:=fun z : Price n × ListOf n × ℝ =>
    strict z.1 z.2.1 z.2.2) ?_ _
  apply Build.limit
  · unfold strict; chrom
  · norm_num

def gapCode (hn : 0 < n) : Build K (fun z : Price n × ℝ => boundaries z.1 z.2)
    (20000*(n+1)*(levels (n+n)+1)) := by
  apply Build.limit
  · refine' (Build.share (f:=fun x : Price n × ℝ => order K hn (x.1,x.1))
      (g:=fun x v e => decide (less x.1 v (x.1 e) =
        less x.1 v (min (x.1 e) (x.1 e-x.2))))
      ((pair (atom .fst) (atom .fst)).seq (orderCode K hn)) _).equal _
    rotate_left 1
    · apply colorTable
      let v := atom (.fst (X:=(Price n × ℝ) × ListOf n) (Y:=Hue n)) (K:=K)
      let z := v.proj₁.proj₁
      let a := atColor z (atom .snd)
      let b := rsub a v.proj₁.proj₂
      let u := (Build.cond (rle a b) a b).equal
        (g:=fun x => min (x.1.1.1 x.2) (x.1.1.1 x.2-x.1.1.2)) (by intro x; rw [min_def])
      exact nEq ((pair z (pair v.proj₂ a)).seq lessCode)
        ((pair z (pair v.proj₂ u)).seq lessCode)
    · intro x; funext i; rw [less_ok,less_ok,← gap_eq]; rfl
  · norm_num; ring_nf; omega

end WLMI.Far
end

/-! # Label and representative of each price group in near-linear time -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Model Model.Build WLMI.Flag WLMI.Ordering
variable {K X : Type} [Field K] [DecidableEq K] {n m r a b t h l J : ℕ}
  {z : Price n} {L : ℝ} {e i : Hue n}

def gate (b : Mark n) : Price n := fun i => if b i then 0 else 1
abbrev Layout (n : ℕ) := ListOf n × Price n × Mark n
def stopAt (w : Layout n) (e : Hue n) :=
  Bisect.lower (fun j => Flag.before w.2.1 w.2.2 e (w.1 j)) (levels (n+n))
def highest (w : Layout n) (d : ℕ) :=
  if d = 0 then (0:ℝ) else ((MM.inside (n+n) (d-1)).map fun j => w.2.1 (w.1 j)).getD 0

variable (K : Type) [Field K] [DecidableEq K] (hn : 0 < n)
def arrange (z : Price n) (L : ℝ) : Layout n :=
  (order K hn (gate (boundaries z L),z),z,boundaries z L)

theorem pref_iff (z : Price n) (L : ℝ) (e : Hue n) (j) :
    (arrange K hn z L).1 j ∈ heads z L e ↔ j.val < #(heads z L e) := by
  classical
  let P := fun i => i ∈ heads z L e
  have hs : (univ.filter P) = heads z L e := by ext; simp [P]
  have hu (i j) (h : precedes (gate (boundaries z L)) z i j) : P j → P i := by
    simp only [P,← before_iff,Flag.before,Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨hj,he⟩
    cases hi : boundaries z L i <;> simp [precedes,gate,hj,hi] at h ⊢ <;> linarith
  simpa only [hs] using! pref K hn (gate (boundaries z L),z) P hu j

theorem stop_ok (z : Price n) (L : ℝ) (e : Hue n) :
    stopAt (arrange K hn z L) e = #(heads z L e) := by
  have hc : #(heads z L e) ≤ n+n :=
    (card_le_univ _).trans_eq (by simp [Color,mul_two])
  apply Bisect.lower_ok hc _ (Nat.le_pow_clog (by decide) _)
  intro i
  exact (before_iff _ _ _ _).trans (pref_iff K hn z L e i)

theorem last_ok (z : Price n) (L : ℝ) (e : Hue n) :
    highest (arrange K hn z L) #(heads z L e) = base z L e := by
  classical
  let s := heads z L e
  let v := arrange K hn z L
  by_cases hs : s.Nonempty
  · have h₀ : 0 < #s := card_pos.mpr hs
    have h₁ : #s ≤ n+n := (card_le_univ _).trans_eq (by simp [Color,mul_two])
    let i : Fin (n+n) := ⟨#s-1,by omega⟩
    have hi : MM.inside (n+n) (#s-1) = some i := by simp [MM.inside,i,show #s-1<n+n by omega]
    have hv : v.1 i ∈ s := (pref_iff K hn z L e i).mpr (show #s-1 < #s by omega)
    change highest v #s = _
    rw [highest,ite_eq_right h₀.ne',hi,base,dite_eq_left hs]
    change z (v.1 i) = (s.image z).max' _
    refine le_antisymm (le_max' _ _ (mem_image_of_mem _ hv)) ?_
    apply max'_le
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨j,rfl⟩ := (bij K hn (gate (boundaries z L),z)).surjective p
    have hj : j.val < #s := (pref_iff K hn z L e j).mp hp
    have hm := mono K hn (gate (boundaries z L),z) (show j ≤ i from show j.val ≤ #s-1 by omega)
    have pick (u) (hu : u ∈ s) : boundaries z L u = true :=
      (Bool.and_eq_true _ _ |>.mp ((before_iff z L e u).mpr hu)).1
    change z (v.1 j) ≤ z (v.1 i)
    change precedes (gate (boundaries z L)) z (v.1 j) (v.1 i) at hm
    change v.1 j ∈ s at hp
    simpa [precedes,gate,pick _ hp,pick _ hv] using hm
  · change ¬(heads z L e).Nonempty at hs
    simp only [base,dite_eq_right hs,highest,card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hs),
      ite_true]

end WLMI.Far
end

/-! # Costed construction of the two arrays attached to a price -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Model Model.Build WLMI.Flag WLMI.Ordering
variable {K X : Type} [Field K] [DecidableEq K] {n m r a b t h l J : ℕ}
  {z : Price n} {L : ℝ} {e i : Hue n}

def gateCode : Build K (@gate n) (250*(n+1)) := by
  apply Build.limit
  · unfold gate; apply colorTable; chrom
  · norm_num; omega

def arrangeCode (hn : 0 < n) : Build K
    (fun z : Price n × ℝ => arrange K hn z.1 z.2) (30000*(n+1)*(levels (n+n)+1)) := by
  apply Build.limit
  · apply Build.share (p:=gapCode hn)
      (g:=fun z b => (order K hn (gate b,z.1),z.1,b))
    exact pair ((pair ((atom .snd).seq gateCode) (atom .fst).proj₁).seq (orderCode K hn))
      (pair (atom .fst).proj₁ (atom .snd))
  · ring_nf; omega

def stopCode : Build K (fun z : Layout n × Hue n => stopAt z.1 z.2)
    (7+(levels (n+n)+1)*600) := by
  refine Bisect.code (a:=500) (F:=fun z : Layout n × Hue n =>
    fun j => Flag.before z.1.2.1 z.1.2.2 z.2 (z.1.1 j)) ?_ _
  apply Build.limit
  · unfold Flag.before; chrom
  · norm_num

def highestCode : Build K (fun z : Layout n × ℕ => highest z.1 z.2) 400 := by
  apply Build.limit
  · unfold highest
    apply Build.cond
    · chrom
    · exact atom .zero
    · apply getD
      · apply mapO
        · exact ((pair (atom .snd) (natural 1)).seq (atom .nsub)).seq (atom (.inside _))
        · chrom
      · chrom
  · norm_num

def groupCode (hn : 0 < n) : Build K
    (fun z : Price n × ℝ => (height z.1 z.2,base z.1 z.2))
    (50000*(n+1)*(levels (n+n)+1)) := by
  apply Build.limit
  · refine' (Build.share (f:=fun z : Price n × ℝ => (arrange K hn z.1 z.2,upto (n+n)))
      (g:=fun _ x => ((fun i => turnReal x.2 (stopAt x.1 i)),
        fun i => highest x.1 (stopAt x.1 i)))
      (pair (arrangeCode hn) (uptoCode _)) _).equal _
    rotate_left 1
    · apply pair
      · apply colorTable
        exact (pair (atom .fst).proj₂.proj₂
          ((pair (atom .fst).proj₂.proj₁ (atom .snd)).seq stopCode)).seq (turnCode _)
      · apply colorTable
        exact (pair (atom .fst).proj₂.proj₁
          ((pair (atom .fst).proj₂.proj₁ (atom .snd)).seq stopCode)).seq highestCode
    · intro z; apply Prod.ext
      · funext i; dsimp only; rw [stop_ok,upto_eq]; rfl
        exact (card_le_univ _).trans_eq (by simp [Color,mul_two])
      · funext i; dsimp only; rw [stop_ok,last_ok]
  · ring_nf; omega

def noteCode (hn : 0 < n) : Build K (fun z : Symbol n × ℝ => note z.1.1 z.1.2 z.2)
    (51000*(n+1)*(levels (n+n)+1)) := by
  apply Build.limit
  · unfold note
    apply Build.share (f:=fun z : Symbol n × ℝ => (height z.1.2 z.2, base z.1.2 z.2))
      (g:=fun z t => (z.1.1,t.1,t.2,z.1.2))
    · exact (pair (atom .fst).proj₂ (atom .snd)).seq (groupCode hn)
    · chrom
  · ring_nf; omega

end WLMI.Far
end

/-! # Reading the rounded solution, without scanning all slots per label -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Model Model.Build WLMI.Flag WLMI.Ordering
variable {K X : Type} [Field K] [DecidableEq K] {n m r a b t h l J : ℕ}
  {z : Price n} {L : ℝ} {e i : Hue n}

def siteOf (v : Lab (n+n) n) :=
  let c := fun i => if v (tag (i,true)) = none then false else true
  (c,fun i => (v (tag (pick c i))).getD i)

def placeCode (hn : 0 < n) : Build K (@locate n (n+n))
    (Scatter.cost n (n+n) (levels (n+n))) :=
  Scatter.code (Buffer.balanced (levels (n+n)) (by omega) (Nat.le_pow_clog (by decide) _))

def siteOfCode : Build K (@siteOf n) (3000*(n+1)) := by
  apply Build.limit
  · unfold siteOf; dsimp only [pick]
    apply pair
    · apply table; chrom
    · apply table; chrom
  · norm_num; omega

def outputCode (hn : 0 < n) :
    Build K (fun z : Wt n × ℝ × Portal.Header n => Copanel.readout z.1 z.2.1 z.2.2)
    (10000*(n+1)*(levels (n+n)+1)) := by
  apply Build.limit
  · apply Build.share (f:=fun z : Wt n × ℝ × Portal.Header n =>
      siteOf (locate z.2.2.labs.2))
      (g:=fun z d => (d.1,fun e => Flag.red z.1 e - z.2.1*z.2.2.y (d.2 e.1)))
    · exact ((atom .snd).proj₂.proj₁.proj₂.seq (placeCode hn)).seq siteOfCode
    · apply pair
      · chrom
      · apply colorTable; unfold Flag.red Portal.Header.y; chrom
  · unfold Scatter.cost; norm_num; ring_nf; omega

def giveCode (hn : 0 < n) (q : ℕ) :
    Build K (fun z : Skin.Message K n r l × Copanel.State K n r => Copanel.give q z.1 z.2)
      (65000*(n+1)*(levels (n+n)+1)+20*q) := by
  apply Build.limit
  · exact (Build.pair ((Build.pair (atom .fst).proj₂.proj₂.proj₁
      (Build.pair (atom .fst).proj₂.proj₂.proj₂.proj₂ (atom .snd).proj₂)).seq (outputCode hn))
      (rt (powerOfTwo q) (atom .fst).proj₂.proj₂.proj₂.proj₂)).seq (noteCode hn)
  · ring_nf; omega

end WLMI.Far
end

/-! # A sparse summand and two narrow factors for the whole starting dictionary -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Gauss WLMI.Flag Skin Copanel
variable {K : Type} [Field K] {n r d k l a t h : ℕ}
  {A : Pack K n r} {p : Lab n (n+n)} {U : Half.Part K n (n+n) d}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

def spike (p : Lab n (n+n)) (i : Fin n) (e : Fin (n+n)) : K :=
  if p i = some e then 1 else 0

def Form (D : Tab K n (n+n)) (p : Lab n (n+n)) (U : Half.Part K n (n+n) d) :=
  ∀ i e, D i e = spike p i e + U.1 i ⬝ᵥ U.2 e

def left (x : Seat K n r) (i : Fin n) : Vec K (r+r) :=
  Half.join (fun j => second x.N x.f x.g i j) (fun j => -x.N j (x.g i))

def right (x : Seat K n r) (e : Fin (n+n)) : Vec K (r+r) :=
  if (untag e).2 then Half.join (fun j => x.Y j (untag e).1) (0 : Vec K r)
  else Half.join (0 : Vec K r)
    (fun j => if Wood.position x.f (lo r (untag e).1) = some j then 1 else 0)

def pieces (x : Seat K n r) : Half.Part K n (n+n) (r+r) := (left x,right x)

theorem pieces_ok (x : Seat K n r) (hx : Copanel.Except x.f x.g) :
    Form (Copanel.table x.Y x.N x.f x.g) (west x.g) (pieces x) := by
  intro i e
  have he := tag_read e
  generalize untag e = u at he
  rcases u with ⟨j,b⟩
  subst e
  have hw : west x.g i = some (tag (j,b)) ↔ x.g i = lo r j ∧ b = false := by
    rw [seated]
    constructor
    · rintro ⟨m,hm,ht⟩
      have eq := congrArg untag ht
      simp only [tag0,read_tag,Prod.mk.injEq] at eq
      exact ⟨eq.1.symm ▸ hm,eq.2⟩
    · rintro ⟨hm,rfl⟩; exact ⟨_,hm,rfl⟩
  cases b
  · simp only [spike,hw,Copanel.table,pieces,left,right,read_tag,Bool.false_eq_true,
      ite_false,Half.join_dot,dotProduct_zero,zero_add,and_true]
    change dictionary x.N x.f x.g i (lo r j) = _
    cases hh : Wood.position x.f (lo r j) with
    | none => simp [dictionary,hh,dotProduct]
    | some u =>
      have hh' : x.f u = lo r j := Option.some.inj (Layer.locate_mem
        (l:=fun k => some (x.f k)) hh)
      have hn : x.g i ≠ lo r j := by rw [← hh']; exact hx.out _ _
      simp [dictionary,hh,hn,dotProduct]
  · simp only [spike,hw,Copanel.table,pieces,left,right,read_tag,Bool.true_eq_false,
      and_false,ite_false,ite_true,Half.join_dot,dotProduct_zero,add_zero,zero_add]
    rfl

variable [DecidableEq K] (Q : Select K n r t) (T : Skin.Kit K n r a)

def origin (x : Copanel.Input K n r) :=
  let z := net x.2.2 (Layer.double x.2.1)
  pieces (prepare Q T x.1 z)

theorem origin_ok (x : Copanel.Input K n r) :
    Form (setUp Q T x).tab.1.1 (setUp Q T x).tab.1.2 (origin Q T x) := by
  obtain ⟨M,h,_⟩ := prepare_ok Q T x.1 (net x.2.2 (Layer.double x.2.1))
  exact pieces_ok _ h.comp

end WLMI.Far
end

/-! # Compiling initialization without forming the n by n matrix -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Gauss WLMI.Flag Skin Copanel
variable {K : Type} [Field K] {n r d k l a t h : ℕ}
  {A : Pack K n r} {p : Lab n (n+n)} {U : Half.Part K n (n+n) d}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Model Model.Build
variable [DecidableEq K] (Q : Select K n r t) (T : Skin.Kit K n r a)

abbrev Pre (K : Type) (n r : ℕ) := Seat K n r × Lab (n+r) r
def factorA (x : Pre K n r) (i : Fin n) : Vec K (r+r) :=
  Half.join (fun j => pull x.1.f x.1.g x.1.N x.2 i (hi n j)) (fun j => -x.1.N j (x.1.g i))

def factorB (x : Pre K n r) (e : Fin (n+n)) : Vec K (r+r) :=
  if (untag e).2 then Half.join (fun j => x.1.Y j (untag e).1) (0 : Vec K r)
  else Half.join (0 : Vec K r)
    (fun j => if x.2 (lo r (untag e).1) = some j then 1 else 0)

def factorACode : Build K (@factorA K _ n r) (1000*(n+1)*(r+1)) := by
  apply Build.limit
  · unfold factorA Seat.f Seat.g Seat.N
    apply Build.table
    apply Half.combine
    · apply Build.table; simp only [pull,Matrix.of_apply]
      apply getD
      · apply mapO
        · exact Build.read (atom .fst).proj₁.proj₂ ((atom .snd).seq (hiV n))
        · apply kneg; apply Gauss.cell <;> scalar
      · apply Build.cond
        · apply ntag
          · scalar
          · exact (atom .snd).seq (hiV n)
        · exact atom .kone
        · exact atom .kzero
    · apply Build.table
      apply kneg; apply Gauss.cell <;> scalar
  · norm_num; ring_nf; omega

def factorBCode : Build K (@factorB K _ n r) (1000*(n+1)*(r+1)) := by
  apply Build.limit
  · unfold factorB Seat.Y
    apply Build.table; apply branch
    · chrom
    · apply Half.combine
      · apply Build.table; apply Gauss.cell <;> chrom
      · exact Half.zeros
    · apply Half.combine Half.zeros
      apply Build.table
      apply Build.cond
      · apply isLabel
        · apply Build.read
          · chrom
          · exact (untagC (atom .fst).proj₂).proj₁.seq (loV r)
        · chrom
      · exact atom .kone
      · exact atom .kzero
  · norm_num; ring_nf; rw [max_eq_right (by omega : 2+r*60 ≤ 2+r*69)]; ring_nf; omega

def piecesCode : Build K (@pieces K _ n r) (3000*(n+r+1)*(r+1)) := by
  apply Build.limit
  · exact (Build.pair (atom .copy) ((atom .snd).proj₂.proj₁.seq locateAll)).seq
      (Build.pair factorACode factorBCode)
  · ring_nf; omega

def startCost (n r : ℕ) := 15000*(n+r+1)*(r+1)

def openCode : Build K (fun z : Wt (n+n) × Wt n × Seat K n r =>
    (Portal.head (Copanel.start z.1 z.2.1 z.2.2),pieces z.2.2)) (startCost n r) := by
  apply Build.limit
  · apply Build.pair
    · apply Build.pair
      · exact Build.pair ((atom .snd).proj₂.proj₂.proj₂.proj₂.proj₁.seq westCode)
          ((atom .snd).proj₂.proj₂.proj₂.proj₁.seq eastCode)
      · apply Build.pair
        · exact Build.pair ((Build.pair (atom .fst)
            (Build.pair (atom .snd).proj₂.proj₂.proj₂.proj₂.proj₂
              (atom .snd).proj₂.proj₂.proj₂.proj₂.proj₁)).seq scoresCode) (atom .snd).proj₁
        · exact Build.pair zeroedCode (atom .fst)
    · exact (atom .snd).proj₂.seq piecesCode
  · unfold startCost; ring_nf; omega

def initialCost (n r t a : ℕ) := 1000*(n+1)+fee n r t a+startCost n r

def initialCode : Build K (fun x : Copanel.Input K n r =>
    (x.2.2,Portal.head (setUp Q T x),origin Q T x)) (initialCost n r t a) := by
  let p : Build K (fun z : Copanel.Input K n r => net z.2.2 (Layer.double z.2.1))
      (100+n*300) := by
    apply Build.limit
    · exact (Build.pair (atom .snd).proj₂ ((atom .snd).proj₁.seq Layer.doubleCode)).seq netCode
    · omega
  apply Build.limit
  · exact Build.pair (atom .snd).proj₂ ((Build.pair p
      (Build.pair ((atom .snd).proj₁.seq Layer.doubleCode)
        ((Build.pair (atom .fst) p).seq (prepareCode Q T)))).seq openCode)
  · unfold initialCost; ring_nf; omega

end WLMI.Far
end

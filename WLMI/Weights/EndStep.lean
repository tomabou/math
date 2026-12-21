import WLMI.Weights.LiftCall

/-! # Dispatch by support size, charging the selected subproblem only -/
noncomputable section
namespace WLMI.Flag
open Finset Function Model Model.Build LV
variable {K : Type} [Field K] [DecidableEq K] {n l s t b c j r g J : ℕ}
  {P : Policy} {w : Wt n} {ρ : ℝ}

def number (w : Wt n) (ρ : ℝ) := sumRange fun i => if ρ < |w i| then (1:ℝ) else 0
def test (j : ℕ) (x : Message K n l) := decide (number x.2.2.1 x.2.2.2.2 ≤ (2:ℝ)^j)

theorem number_eq (w : Wt n) (ρ : ℝ) : number w ρ = ((outliers w ρ).card:ℝ) := by
  rw [number,sumRange_eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl

omit [Field K] [DecidableEq K] in
@[simp] theorem test_ok (j : ℕ) (z : Alphabet K l) (A : Family K n) (h : Colors n) :
    test j (z,A,w,h,ρ) = true ↔ (outliers w ρ).card ≤ 2^j := by
  simp only [test,decide_eq_true_eq,number_eq]
  norm_cast

def testCode (j : ℕ) : Build K (@test K n l j) (500*(n+1)+20*j) := by
  apply Build.limit
  · unfold test number sumRange
    apply rle
    · apply Build.fold
      · chrom
      · apply radd
        · apply Build.cond <;> chrom
        · chrom
    · exact powerOfTwo j
  · norm_num; ring_nf; omega

def dispatchTime (n j : ℕ) := (j+1)*(550*(n+1)+20*j)

mirror_code WLMI.Flag.testCode

structure Responsive (p : Return K n l) (P : Policy) (g s t r b : ℕ) : Prop where
  run : ∀ z A (w : Wt n) a h ρ, Distinct z → 0 ≤ ρ → Feeds P A w a ρ →
    Admits (Option.some g) ρ w → (outliers w ρ).card ≤ s →
    p.Gives l (z,A,w,h,ρ) b (t+2*((outliers w ρ).card+1)*r) (Advance P A w a h ρ)

def Adaptive (n l : ℕ) (P : Policy)
    (g t r b c : ℕ) :=
  Realizer (fun p : ∀ o : Twin.World, Return o.El n l => coherent% p) fun p => ∀ o,
      Responsive (p o) P g n t r b ∧ (p o).cost ≤ c

def selector_aux (hn : 0 < n) (hc : ∀ s, 0 < s → s ≤ n →
    CutBound n l P (Option.some g) s (t+s*r) b c) (j : ℕ) :
    Realizer (fun p : ∀ o : Twin.World, Return o.El n l => coherent% p) fun p => ∀ o,
      Responsive (p o) P g (2^j) (t+dispatchTime n j) r b ∧
      (p o).cost ≤ (j+1)*(c+1) := by
  induction j with
  | zero =>
    let packet := hc 1 (by decide) hn
    let p := packet.program
    have ep : coherent% p := packet.joint
    have hh := packet.cert
    refine ⟨p,ep,fun o => ?_⟩
    obtain ⟨hp,ht⟩ := hh o
    refine ⟨⟨?_⟩,by dsimp only [p]; omega⟩
    intro z A w a h ρ hz hr ha hw hu
    exact (hp.run z A w a h ρ hz hr ha hw hu).loosen
      (Nat.add_le_add (Nat.le_add_right ..) (Nat.mul_le_mul_right _ (by omega))) le_rfl
  | succ j ih =>
    let packet := ih
    let p := packet.program
    have ep : coherent% p := packet.joint
    have hh := packet.cert
    let s := min n (2^(j+1))
    let packet := hc s (by unfold s; positivity) (min_le_left ..)
    let q := packet.program
    have eq' : coherent% q := packet.joint
    have hi := packet.cert
    refine ⟨fun o => Jet.branch (testCode j) (p o) (q o),?_,fun o => ?_⟩
    · together [ep,eq']
    obtain ⟨hp,ht⟩ := hh o
    obtain ⟨hq,ht'⟩ := hi o
    refine ⟨⟨?_⟩,?_⟩
    · intro z A w a h ρ hz hr ha hw hu
      have hsel : (if test j (z,A,w,h,ρ) then p o else q o).Gives l (z,A,w,h,ρ) b
          (t+dispatchTime n j + 2*((outliers w ρ).card+1)*r) (Advance P A w a h ρ) := by
        by_cases hs : (outliers w ρ).card ≤ 2^j
        · rw [ite_eq_left ((test_ok ..).mpr hs)]
          exact hp.run z A w a h ρ hz hr ha hw hs
        · rw [ite_eq_right (mt (test_ok ..).mp hs)]
          have hso : (outliers w ρ).card ≤ s := le_min
            ((card_le_univ _).trans_eq (Fintype.card_fin _)) hu
          have hh : s ≤ 2*((outliers w ρ).card+1) := by unfold s; rw [pow_succ]; omega
          exact (hq.run z A w a h ρ hz hr ha hw hso).loosen
            (Nat.add_le_add (Nat.le_add_right ..) (Nat.mul_le_mul_right _ hh)) le_rfl
      exact (Jet.branch_ok (testCode j) (p o) (q o) _ hsel).loosen
        (by unfold dispatchTime; ring_nf; omega) le_rfl
    · rw [Jet.cost_branch,Nat.succ_mul (j+1)]; dsimp only [p,q]; omega

def adaptive (hn : 0 < n) (hJ : n ≤ 2^J) (hc : ∀ s, 0 < s → s ≤ n →
    CutBound n l P (Option.some g) s (t+s*r) b c) :
    Adaptive n l P g (t+dispatchTime n J) r b ((J+1)*(c+1)) := by
  let packet := selector_aux hn hc J
  let p := packet.program
  have ep : coherent% p := packet.joint
  have hh := packet.cert
  refine ⟨p,ep,fun o => ?_⟩
  obtain ⟨hp,ht⟩ := hh o
  exact ⟨⟨fun z A w a h ρ hz hr ha hw hu => hp.run z A w a h ρ hz hr ha hw (hu.trans hJ)⟩,ht⟩

end WLMI.Flag
end

/-!
# Opening a major iteration

First fit the original weights to the current price classes. A child may
use the larger of the input tolerance and the resulting quantile. A
zero exception budget is handled without invoking a child.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Function LV Model
variable {K : Type} [Field K] [DecidableEq K] {n k l J D g : ℕ}
  {P : Policy} {A : Family K n} {w : Wt n} {a h : Colors n} {z : Alphabet K l}
  {p u : Price n} {s : Reply K n} {τ δ ρ : ℝ} {v : Fit n}

abbrev Round (K : Type) (n l : ℕ) := Message K n l × Price n
abbrev Opened (K : Type) (n : ℕ) := ℝ × Reply K n
abbrev Begin (K : Type) [Field K] [DecidableEq K] (n l : ℕ) :=
  Jet K (Round K n l) (Opened K n)

def Normal (P : Policy) (a : Colors n) (x : Round K n l) :=
  Distinct x.1.1 ∧ 0 ≤ x.1.2.2.2.2 ∧ Aligned (law x.1.2.1) x.2 ∧
    Feeds P x.1.2.1 x.1.2.2.1 a x.1.2.2.2.2

def Finishes (P : Policy) (a : Colors n) (x : Round K n l) (d : Memo n) :=
  Answers P x.1.2.1 x.1.2.2.1 a x.1.2.2.2.1 x.1.2.2.2.2 d

structure OpenOK (P : Policy) (k : ℕ) (A : Family K n) (w : Wt n)
    (a h : Colors n) (τ : ℝ) (p : Price n) (y : Opened K n) : Prop where
  valid : Advance P A w a h y.1 y.2
  refines : Flat y.2.2.1 p
  allowed : τ ≤ y.1
  hard : τ < y.1 → Hard p w k (y.1 / Ball.factor (n+n))

def Prepares (P : Policy) (k : ℕ) (a : Colors n) (x : Round K n l) :=
  OpenOK P k x.1.2.1 x.1.2.2.1 a x.1.2.2.2.1 x.1.2.2.2.2 x.2

def Opening (n l : ℕ) (P : Policy) (k t b c : ℕ) :=
  Realizer (fun p : ∀ o : Twin.World, Begin o.El n l => coherent% p) fun p => ∀ o,
    (p o).cost ≤ c ∧ ∀ a x, Normal P a x → (p o).Gives l x b t (Prepares P k a x)

def sizeOK (P : Policy) (n J D g : ℕ) :=
  Options n D J (amp P.span) ∧ n ≤ 2^J ∧
    (4*n+1)*amp P.span*amp (D*(J+1)) ≤ amp g

theorem OpenOK.ready (ho : OpenOK P k A w a h τ p (ρ,s)) (ht : 0 ≤ τ)
    (hg : sizeOK P n J D g) :
    Ready s.2.1 s.2.2.1 w τ ρ (amp P.span) D k (k+1) J J (potential p) g := by
  have hρ : 0 ≤ ρ := ht.trans ho.allowed
  refine ⟨hg.1,ht,ho.valid.info.2.1,hρ,le_rfl,
    hg.2.1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),potential_mono ho.refines,?_,?_⟩
  · intro i
    have h₁ := ho.valid.info.2.2 i
    change |w i - diff s.2.2.1 i| ≤ amp P.span * ρ at h₁
    calc
      _ ≤ (4*n+1)*(amp P.span*ρ)*amp (D*(J+1)) := by
        unfold amp; unfold amp at h₁; gcongr
      _ = (4*n+1)*amp P.span*amp (D*(J+1))*ρ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hg.2.2 hρ
  · intro he q v hq hv hc
    have hl : τ < ρ := he.trans_le (div_le_self hρ (amp_one D))
    have hh := (ho.hard hl).progress (hq.trans ho.refines) hv hc (lower_ok hg.1 hρ)
    omega

theorem start_valid (hf : Fits p w k J v) (ht : 0 ≤ τ)
    (hp : Aligned (law A) p) (hr : Advance P A (w-diff v.1) a h (max v.2 τ) s) :
    OpenOK P k A w a h τ p (max v.2 τ,renew p v.1 s) := by
  refine ⟨hr.renew hp hf.plain,lex_pre _ _,le_max_right ..,?_⟩
  intro h'
  have he : τ < v.2 := by simpa using h'
  rw [max_eq_left he.le]
  exact hf.hard (ht.trans_lt he)

def bypass (A : Family K n) (p : Price n) (w : Wt n) (v : Fit n) (τ : ℝ) : Opened K n :=
  (max v.2 τ,A,p,v.1,v.1+red (w-diff v.1))

theorem bypass_ok (hf : Fits p w 0 J v) (ht : 0 ≤ τ)
    (hp : Aligned (law A) p) (ha : Feeds P A w a τ) :
    OpenOK P 0 A w a h τ p (bypass A p w v τ) := by
  have he : outliers (w-diff v.1) v.2 = ∅ :=
    Finset.card_eq_zero.mp (by have := hf.exceptions; simpa using this)
  have hh (i) : |(w-diff v.1) i| ≤ v.2 := le_of_not_gt fun hu =>
    Finset.notMem_empty i (he ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu⟩ :
      i ∈ outliers (w-diff v.1) v.2))
  have hb (e : Color (Fin n)) : |red (w-diff v.1) e| ≤ v.2 := by
    unfold red; split
    · exact hh _
    · simpa using hf.nonneg
  let E := v.2+v.2
  let M := amp P.margin*max v.2 τ
  have hm := hf.nonneg
  refine ⟨⟨E,M+n*(E+M),?_,add_nonneg hm hm,le_rfl⟩,fun _ _ => id,le_max_right ..,?_⟩
  · refine ⟨hp,ha.live,hf.plain,?_,fun _ => ?_,fun _ => ?_⟩
    · intro i
      exact (hh i).trans ((le_max_left _ _).trans
        (le_mul_of_one_le_left (le_max_of_le_right ht) (amp_one _)))
    · funext i
      simp [bypass,Pi.add_apply,diff,red]
      ring
    · apply Bonds.flat hf.plain hp ha.live
      refine ⟨?_,fun _ _ hx hn => False.elim (hn hx)⟩
      intro i e _
      unfold slack E; linarith [abs_le.mp (hb (pick a i)),abs_le.mp (hb e)]
  · intro hx
    have he : τ < v.2 := by simpa [bypass] using hx
    simp only [bypass,max_eq_left he.le]
    exact hf.hard (ht.trans_lt he)

end WLMI.Flag
end

/-! # Code and execution bound for opening one iteration -/
noncomputable section
namespace WLMI.Flag
open Model Model.Build LV
variable {K X : Type} [Field K] [DecidableEq K] {n k J l t b c : ℕ} {P : Policy}

def maxR : Build K (fun z : ℝ × ℝ => max z.1 z.2) 50 := by
  apply Build.limit
  · apply Build.equal (f:=fun z : ℝ × ℝ => if z.1 ≤ z.2 then z.2 else z.1)
    · chrom
    · intro x; rw [max_def]
  · decide

abbrev Prepared (K : Type) (n l : ℕ) := Price n × Price n × Message K n l

def ask (p : Price n) (x : Message K n l) (v : Fit n) : Prepared K n l :=
  (p,v.1,x.1,x.2.1,x.2.2.1-diff v.1,x.2.2.2.1,max v.2 x.2.2.2.2)

def toFit (f : Fitter K n k J) :
    Build K (fun x : Round K n l => f.fit x.2 x.1.2.2.1) (30+graphTime n k J) :=
  ((pair (atom .snd) (atom .fst).proj₂.proj₂.proj₁).seq f.code).limit (by omega)

def askCode : Build K (fun z : Round K n l × Fit n => ask z.1.2 z.1.1 z.2)
    (1000*(n+1)) := by
  apply Build.limit
  · let r := atom (.fst (X:=Round K n l) (Y:=Fit n)) (K:=K)
    let m := r.proj₁
    let w := (pair m.proj₂.proj₂.proj₁ (atom .snd).proj₁).seq residualCode
    let d := (pair (atom .snd).proj₂ m.proj₂.proj₂.proj₂.proj₂).seq maxR
    exact pair r.proj₂ (pair (atom .snd).proj₁
      (pair m.proj₁ (pair m.proj₂.proj₁ (pair w (pair m.proj₂.proj₂.proj₂.proj₁ d)))))
  · omega

def prepCode (f : Fitter K n k J) :
    Build K (fun x : Round K n l => ask x.2 x.1 (f.fit x.2 x.1.2.2.1))
      (1100*(n+1)+graphTime n k J) :=
  ((pair (atom .copy) (toFit f)).seq askCode).limit (by omega)

def afterCode : Build K (fun z : Prepared K n l × Reply K n =>
    (z.1.2.2.2.2.2.2,renew z.1.1 z.1.2.1 z.2)) (29000*(n+1)^2) := by
  apply Build.limit
  · exact pair (atom .fst).proj₂.proj₂.proj₂.proj₂.proj₂.proj₂
      ((pair (atom .fst).proj₁ (pair (atom .fst).proj₂.proj₁ (atom .snd))).seq combineCode)
  · ring_nf; omega

def bypassCode : Build K (fun z : Round K n l × Fit n =>
    bypass z.1.1.2.1 z.1.2 z.1.1.2.2.1 z.2 z.1.1.2.2.2.2) (4000*(n+1)) := by
  apply Build.limit
  · let r := atom (.fst (X:=Round K n l) (Y:=Fit n)) (K:=K)
    let m := r.proj₁
    let w := (pair m.proj₂.proj₂.proj₁ (atom .snd).proj₁).seq residualCode
    let d := (pair (atom .snd).proj₂ m.proj₂.proj₂.proj₂.proj₂).seq maxR
    have redCode : Build K (@red (Fin n)) (500*(n+1)) := by
      apply Build.limit
      · unfold red; apply colorTable; chrom
      · norm_num; ring_nf; omega
    exact pair d (pair m.proj₂.proj₁ (pair r.proj₂ (pair (atom .snd).proj₁
      ((pair (atom .snd).proj₁ (w.seq redCode)).seq addPaint))))
  · omega

def openingTime (n J k : ℕ) := 34000*(n+1)^2+graphTime n k J

mirror_code WLMI.Flag.toFit
mirror_code WLMI.Flag.maxR
mirror_code WLMI.Flag.askCode
mirror_code WLMI.Flag.prepCode
mirror_code WLMI.Flag.bypassCode
mirror_code WLMI.Flag.afterCode

def base_opening (F : ∀ o : Twin.World, Fitter o.El n 0 J) (eF : coherent% F) :
    Opening n l P 0 (openingTime n J 0) 0 1 := by
  refine ⟨fun o => Jet.plain ((pair (atom .copy) (toFit (F o))).seq bypassCode),?_,fun o => ?_⟩
  · together [eF]
  let f := F o
  let p := (pair (atom .copy) (toFit (l:=l) f)).seq bypassCode
  refine ⟨le_rfl,?_⟩
  rintro a ⟨⟨z,A,w,h,τ⟩,u⟩ ⟨_,ht,hp,ha⟩
  apply Jet.Gives.loosen (Jet.plain_ok p _ ?_) _ le_rfl
  · exact bypass_ok (f.spec u w) ht hp ha
  · unfold openingTime; ring_nf; omega

set_option maxHeartbeats 520000 in
def opening_ok (F : ∀ o : Twin.World, Fitter o.El n k J) (eF : coherent% F)
    (h : CutBound n l P none (min n (k*Ball.quota J)) t b c) :
    Opening n l P k (openingTime n J k + t) b c := by
  let packet := h
  let p₀ := packet.program
  have ep : coherent% p₀ := packet.joint
  have hp₀ := packet.cert
  refine ⟨fun o => ((((p₀ o).input ((atom .snd).proj₂
    (X:=Prepared o.El n l))).carry.applyB afterCode).input (prepCode (F o))),?_,fun o => ?_⟩
  · together [ep,eF]
  let f := F o
  let p := p₀ o
  obtain ⟨hp,hc⟩ := hp₀ o
  let B : Build o.El (fun x : Prepared o.El n l => x.2.2) 4 := (atom .snd).proj₂
  let y := (p.input B).carry.applyB afterCode
  change (y.input (prepCode f)).cost ≤ c ∧ _
  refine ⟨?_,?_⟩
  · simp only [y,Jet.cost_input,Jet.cost_applyB,Jet.cost_carry]; exact hc
  rintro a ⟨⟨z,A,w,h,τ⟩,u⟩ ⟨hz,ht,hp',ha⟩
  let v := f.fit u w
  have hv := f.spec u w
  have hd : τ ≤ max v.2 τ := le_max_right _ _
  have ho : (outliers (w-diff v.1) (max v.2 τ)).card ≤ min n (k*Ball.quota J) :=
    le_min ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
      ((threshold_mono _ (le_max_left ..)).trans hv.exceptions)
  have hq := hp.run z A (w-diff v.1) a h (max v.2 τ) hz (ht.trans hd)
    ((ha.shift hp' hv.plain).loosen hd) trivial ho
  have hh := (Jet.Gives.input B (x:=ask u (z,A,w,h,τ) v) hq).carry
  apply Jet.Gives.loosen (Jet.Gives.input (prepCode f) (x:=((z,A,w,h,τ),u))
    (Jet.Gives.applyB afterCode (Q:=Prepares P k a ((z,A,w,h,τ),u)) hh ?_)) _ le_rfl
  · rintro ⟨x,s⟩ ⟨hx,hs⟩
    change x = ask u (z,A,w,h,τ) v at hx
    subst x
    exact start_valid hv ht hp' hs
  · unfold openingTime; ring_nf; omega

end WLMI.Flag
end

/-! # The two possible endings of an iteration -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open LV Model
variable {K : Type} [Field K] [DecidableEq K] {n k l J D g : ℕ}
  {P : Policy} {A : Family K n} {w : Wt n} {a h : Colors n} {z : Alphabet K l}
  {p u : Price n} {s r : Reply K n} {τ δ ρ : ℝ} {d : Memo n} {v : Target n}

abbrev Both (K : Type) (n : ℕ) := Life K n × Life K n
abbrev Ending (K : Type) (n l : ℕ) := (Round K n l × Both K n) ⊕ Memo n
abbrev New (K : Type) (n l : ℕ) := Round K n l × Opened K n
abbrev Pending (K : Type) (n l : ℕ) := New K n l × Target n

def undo (z : Both K n × Memo n) := graft (z.1.1,graft (z.1.2,z.2))
def place (x : New K n l) : Plot n :=
  (x.2.2.2.1,x.2.2.2.2.1,x.1.1.2.2.1,x.1.1.2.2.2.2,x.2.1)

def offerTo (x : Pending K n l) : Message K n l :=
  let m := x.1.1.1
  (m.1,x.1.2.2.1,m.2.2.1-diff x.2.2.1,m.2.2.2.1,x.2.2.2)

def recordFor (P : Policy) (x : New K n l) (y : Reply K n) :=
  life P.error P.margin y x.1.1.2.2.2.1 x.1.1.2.2.2.2

def last (P : Policy) (x : Pending K n l) (d : Memo n) : Ending K n l :=
  .inr (graft (recordFor P x.1 x.1.2.2,renewD x.1.2.2.2.1 x.2.2.1 d))

def again (P : Policy) (x : Pending K n l) (r : Reply K n) : Ending K n l :=
  let m := x.1.1.1
  let y := renew x.1.2.2.2.1 x.2.2.1 r
  .inl (((m.1,y.1,m.2.2),y.2.1),recordFor P x.1 x.1.2.2, recordFor P x.1 y)

def prepared (P : Policy) (k : ℕ) (a : Colors n) (x : New K n l) :=
  Normal P a x.1 ∧ Prepares P k a x.1 x.2

def decided (P : Policy) (k J g : ℕ) (a : Colors n) (x : Pending K n l) :=
  prepared P k a x.1 ∧
  GoalScale x.1.2.2.2.1 x.1.1.1.2.2.1 (amp P.span) x.1.1.1.2.2.2.2 k
    (potential x.1.1.2) J g x.2

def supportAt (x : Pending K n l) :=
  (outliers (offerTo x).2.2.1 (offerTo x).2.2.2.2).card

def doneStage (P : Policy) (a : Colors n) (x : Round K n l) (y : Ending K n l) :=
  ∃ d, y = .inr d ∧ Finishes P a x d

def continues (P : Policy) (k J : ℕ) (a : Colors n) (x : Round K n l) (s : ℕ)
    (y : Ending K n l) :=
  ∃ u b, y = .inl (u,b) ∧ Normal P a u ∧ potential u.2+k+1 ≤ potential x.2 ∧
    s ≤ 2*Ball.quota J*(potential x.2-potential u.2) ∧
    ∀ d, Finishes P a u d → Finishes P a x (undo (b,d))

variable {x : New K n l} {y : Pending K n l}

theorem prepared.decide (hc : prepared P k a x) (f : Families K n J) (hg : sizeOK P n J D g) :
    decided P k J g a (x,plan D f J (k+1) (place x)) := by
  obtain ⟨⟨⟨z,A,w,h,τ⟩,p⟩,ρ,s⟩ := x
  have ho : OpenOK P k A w a h τ p (ρ,s) := hc.2
  exact ⟨hc,plan_ok f (ho.ready hc.1.2.1 hg)⟩

theorem decided.valid (hc : decided P k J g a y) : Distinct (offerTo y).1 ∧
    0 ≤ (offerTo y).2.2.2.2 ∧
    Feeds P (offerTo y).2.1 (offerTo y).2.2.1 a (offerTo y).2.2.2.2 ∧
    Admits (.some g) (offerTo y).2.2.2.2 (offerTo y).2.2.1 := by
  obtain ⟨⟨⟨⟨z,A,w,h,τ⟩,p⟩,ρ,s⟩,v⟩ := y
  obtain ⟨⟨⟨hz,ht,_,ha⟩,ho⟩,hv⟩ := hc
  change OpenOK P k A w a h τ p (ρ,s) at ho
  have hh : τ ≤ v.2.2 := by
    cases he : v.1 with
    | true => exact (hv.finish he).ge
    | false => exact (hv.step he).1.le
  exact ⟨hz,ht.trans hh,((ho.valid.feed ha).loosen hh).shift ho.valid.info.1 hv.plain,hv.full⟩

theorem decided.finish (hc : decided P k J g a y) (he : y.2.1 = true)
    (hd : Answers P (offerTo y).2.1 (offerTo y).2.2.1 a (offerTo y).2.2.2.1
      (offerTo y).2.2.2.2 d) :
    doneStage P a y.1.1 (last P y d) := by
  obtain ⟨⟨⟨⟨z,A,w,h,τ⟩,p⟩,ρ,s⟩,v⟩ := y
  obtain ⟨⟨⟨_,ht,_,_⟩,ho⟩,hv⟩ := hc
  change OpenOK P k A w a h τ p (ρ,s) at ho
  change Answers P s.1 (w-diff v.2.1) a h v.2.2 d at hd
  have heq : v.2.2 = τ := hv.finish he
  rw [heq] at hd
  have hh : Answers P s.1 w a h τ (renewD s.2.1 v.2.1 d) :=
    Success.restore hd ho.valid.info.1 hv.plain (represented _)
  exact ⟨_,rfl,ho.valid.graft ht ho.allowed hh⟩

theorem decided.again (hc : decided P k J g a y) (he : y.2.1 = false)
    (hr : Advance P (offerTo y).2.1 (offerTo y).2.2.1 a (offerTo y).2.2.2.1
      (offerTo y).2.2.2.2 r) :
    continues P k J a y.1.1 (supportAt y) (again P y r) := by
  obtain ⟨⟨⟨⟨z,A,w,h,τ⟩,p⟩,ρ,s⟩,v⟩ := y
  obtain ⟨⟨⟨hz,ht,_,ha⟩,ho⟩,hv⟩ := hc
  change OpenOK P k A w a h τ p (ρ,s) at ho
  change Advance P s.1 (w-diff v.2.1) a h v.2.2 r at hr
  have hu := hr.renew ho.valid.info.1 hv.plain
  let u := renew s.2.1 v.2.1 r
  obtain ⟨hτ,hq⟩ := hv.step he
  obtain ⟨hb,hs⟩ := hq u.2.1 u.2.2.1 (lex_pre _ _) hu.info.2.1 hu.info.2.2
  refine ⟨((z,u.1,w,h,τ),u.2.1),_,rfl,⟨hz,ht,hu.info.1,hu.feed (ho.valid.feed ha)⟩,hb,hs,?_⟩
  intro d hd
  exact ho.valid.graft ht ho.allowed (hu.graft ht hτ.le hd)

end WLMI.Flag
end

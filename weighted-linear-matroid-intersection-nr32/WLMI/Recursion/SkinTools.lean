import WLMI.Height.DropWide
import WLMI.Uniformity.TwinWide
import WLMI.Pairs.SkinStart
import WLMI.Random.JetFold

/-! # Contracts and lifting with a fixed bound on the rank of red columns -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Split
open Function Model Model.Build LV WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m l t b c q r s a u v j k J : ℕ}
  {P Q : Policy} {ρ : ℝ}

variable {g : Flag.Range}

structure Computes (p : Skin.Call K n r l) (P : Policy) (window : Flag.Range) (t b : ℕ) : Prop where
  run : ∀ (z : Alphabet K l) (A : Pack K n r) (w : Wt n) (a h : Colors n) (τ : ℝ),
    Distinct z → 0 ≤ τ → Feeds P (view A) w a τ → Admits window τ w →
      p.Gives l (z,A,w,h,τ) b t (Answers P (view A) w a h τ)

structure Reduces (p : Skin.Return K n r l) (P : Policy) (window : Flag.Range) (s t b : ℕ) : Prop where
  run : ∀ (z : Alphabet K l) (A : Pack K n r) (w : Wt n) (a h : Colors n) (τ : ℝ),
    Distinct z → 0 ≤ τ → Feeds P (view A) w a τ → Admits window τ w →
      (outliers w τ).card ≤ s → p.Gives l (z,A,w,h,τ) b t
        (fun y => Advance P (view A) w a h τ (showCut y))

def CallBound (n r l : ℕ) (P : Policy) (g : Range)
    (t b c : ℕ) :=
  Realizer (fun p : ∀ o : Twin.World, Skin.Call o.El n r l => coherent% p) fun p => ∀ o, Computes (p o) P g t b ∧ (p o).cost ≤ c

def CutBound (n r l : ℕ) (P : Policy) (g : Range)
    (s t b c : ℕ) :=
  Realizer (fun p : ∀ o : Twin.World, Skin.Return o.El n r l => coherent% p) fun p => ∀ o, Reduces (p o) P g s t b ∧ (p o).cost ≤ c

def CallBound.weaken {t' b' c' : ℕ} (h : CallBound n r l P g t b c)
    (ht : t ≤ t') (hb : b ≤ b') (hc : c ≤ c') : CallBound n r l P g t' b' c' := by
  let packet := h
  let p := packet.program
  have hc₀ : coherent% p := packet.joint
  have he := packet.cert
  refine ⟨p,hc₀,fun o => ?_⟩
  obtain ⟨hp,hc'⟩ := he o
  refine ⟨⟨?_⟩,hc'.trans hc⟩
  intro z A w x y ρ hs hr hx hw
  exact (hp.run z A w x y ρ hs hr hx hw).loosen ht hb

def CutBound.weaken {s' t' b' c' : ℕ} (h : CutBound n r l P g s t b c)
    (hs : s' ≤ s) (ht : t ≤ t') (hb : b ≤ b') (hc : c ≤ c') :
    CutBound n r l P g s' t' b' c' := by
  let packet := h
  let p := packet.program
  have hc₀ : coherent% p := packet.joint
  have he := packet.cert
  refine ⟨p,hc₀,fun o => ?_⟩
  obtain ⟨hp,hc'⟩ := he o
  refine ⟨⟨?_⟩,hc'.trans hc⟩
  intro z A w x y ρ hz hr hx hw hd
  exact (hp.run z A w x y ρ hz hr hx hw (hd.trans hs)).loosen ht hb

def fee (n r l t u q e : ℕ) :=
  3*Skin.downWork n l t u q e+12000*(n+1)*(r+Ordering.levels n+1)
def tape (n l : ℕ) := 20*(n+1)*(l+1)

theorem lift_ok (T : Skin.Kit K (n+m) r a) (U : Lookup K n m u)
    (hn : 0 < n+m) (hs : n+m+(n+m) < 2^l)
    (h : FitsPolicy P Q (n+m) q) {p : Skin.Call K n r l} (hp : Computes p Q g t b) :
    Reduces (sorted hn (Height.Local.wideCall T ⟨0,hn⟩ U p q Q.error)) P g n
      (fee (n+m) r l a u q Q.error + t) (Skin.downRisk (n+m) + b) := by
  constructor
  intro z A w x y ρ hz hr hx hw ho
  let f := desc K hn w
  have ht := desc_tail (K:=K) hn ho
  have hm : 2^q*ρ*(2*n:ℝ) ≤ amp Q.margin*ρ := by
    have hu : amp q*(2*n:ℝ) ≤ amp Q.margin :=
      le_trans (by have := amp_pos q; gcongr; omega) h.space
    unfold amp at hu ⊢
    linarith only [mul_le_mul_of_nonneg_right hu hr]
  have hh : amp P.debt*ρ + m*ρ ≤ amp Q.debt*ρ := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hr
    exact le_trans (by gcongr; omega) h.loss
  have hx : Aim (law (view (restrict A f))) (w ∘ f) (x ∘ f) (amp P.debt*ρ) := by
    rw [view_label]; exact Aim.label hx f
  have he := Height.Local.wideCall_ok (p:=p) (e:=Q.error) (h:=y ∘ f) (L:=amp Q.span*ρ)
    (c:=t) (b:=b) T ⟨0,hn⟩ U q hz (by omega) hx hr ht hm
    (fun D hD => hp.run z D _ _ _ ρ hz hr (hD.relax hh) (hw.map (f ∘ lo m)))
  have ha := sorted_ok hn (a:=x) (A:=A) (w:=w) (h:=y) he
  exact ha.weaken (fun _ hu => Lift.compatible h hr hu) (by unfold fee; omega) le_rfl

abbrev Lookups (K : Type) [Field K] [DecidableEq K] (n u : ℕ) :=
  ∀ {s m : ℕ}, s+m=n → Lookup K s m u

def CallBound.liftAt (hp : CallBound s r l Q g t b c)
    (T : ∀ o : Twin.World, Skin.Kit o.El n r a) (eT : coherent% T)
    (U : ∀ o : Twin.World, Lookups o.El n u)
    (eU : ∀ {s m : ℕ} (he : s+m=n), coherent% (fun o : Twin.World => U o he))
    (hn : 0 < n) (hl : n+n < 2^l) (h : FitsPolicy P Q n q) (m : ℕ) (dims : s+m=n) :
    CutBound n r l P g s (fee n r l a u q Q.error+t) (Skin.downRisk n+b) (c+tape n l) := by
  subst n
  let packet := hp
  let p := packet.program
  have ep : coherent% p := packet.joint
  have hh := packet.cert
  refine ⟨fun o => sorted hn (Height.Local.wideCall (T o) ⟨0,hn⟩ (U o rfl) (p o) q Q.error),?_,fun o => ?_⟩
  · have e' := eU (s:=s) (m:=m) rfl
    together [ep,eT,e']
  obtain ⟨hu,he⟩ := hh o
  exact ⟨lift_ok (T o) (U o rfl) hn hl h hu,
    (Height.Local.wideCall_cost (T o) ⟨0,hn⟩ (U o rfl) (p o) q Q.error).trans (Nat.add_le_add he le_rfl)⟩

def CallBound.lift (hp : CallBound s r l Q g t b c)
    (T : ∀ o : Twin.World, Skin.Kit o.El n r a) (eT : coherent% T)
    (U : ∀ o : Twin.World, Lookups o.El n u)
    (eU : ∀ {s m : ℕ} (he : s+m=n), coherent% (fun o : Twin.World => U o he))
    (hn : 0 < n) (hl : n+n < 2^l) (h : FitsPolicy P Q n q) (hs : s ≤ n) :
    CutBound n r l P g s (fee n r l a u q Q.error+t) (Skin.downRisk n+b) (c+tape n l) :=
  hp.liftAt T eT U eU hn hl h (n-s) (Nat.add_sub_of_le hs)

theorem full (Q : Copanel.Select K n r t) (T : Skin.Kit K n r a)
    (B : MM.Product K n n r b) {N h : ℕ} (G : Three.Gear n N h k)
    (I : Spine.Kit K n h) (M : Spine.Motor K n r h l) (ho : DigitsOK P n) (j : ℕ) :
    Computes (Copanel.call Q T B G I M j P.margin) P (some j)
      (Copanel.work M t a b k j P.margin) ((j+1)*Spine.danger n N) := by
  constructor
  intro z A w a h τ _ ht ha hw
  have hh : 0 ≤ amp P.debt*τ := mul_nonneg (amp_pos _).le ht
  have hs : amp P.debt*τ+3*n*τ ≤ amp P.margin*τ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right ho.gap ht
  apply (Copanel.call_ok (d:=h) (s₀:=z) Q T B G I M (j:=j) (q:=P.margin) hw ha ht hh hs).weaken
    _ le_rfl le_rfl
  intro d hd
  apply hd.weaken
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ho.span ht
  · rw [← add_mul]; exact mul_le_mul_of_nonneg_right ho.error ht
  · exact le_rfl

end WLMI.Skin.Split
end

/-! # Extracting an exact price in the compact representation -/
noncomputable section
namespace WLMI.Skin.Split
open Function LV Model Model.Build WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n r l t b : ℕ} {P : Policy}

abbrev Request (K : Type) (n r l : ℕ) := Alphabet K l × Pack K n r × Wt n

def beginMsg (v : Request K n r l) : Skin.Message K n r l := (v.1,v.2.1,v.2.2,fun _ => false,0)
def againMsg (v : Skin.Message K n r l × Memo n) : Skin.Message K n r l :=
  (v.1.1,v.1.2.1,v.1.2.2.1,v.2.1,0)
def save (v : Skin.Message K n r l × Memo n) : SignedPrice n :=
  (v.1.2.2.2.1,v.2.2.2.2)

def beginMsgCode : Build K (@beginMsg K n r l) (50*(n+1)) := by
  apply Build.limit
  · unfold beginMsg; exact pair (atom .fst) (pair (atom .snd).proj₁
      (pair (atom .snd).proj₂ (pair (table (atom .no)) (atom .zero))))
  · ring_nf; omega

def againMsgCode : Build K (@againMsg K n r l) 100 := by
  apply Build.limit
  · unfold againMsg; chrom
  · omega

def saveCode : Build K (@save K n r l) 100 := by
  apply Build.limit
  · unfold save; chrom
  · omega

def twice (p : Skin.Call K n r l) : Jet K (Request K n r l) (SignedPrice n) :=
  (p.carry.link ((p.carry.applyB saveCode).input againMsgCode)).input beginMsgCode

theorem twice_cost (p : Skin.Call K n r l) : (twice p).cost = p.cost+p.cost+1 := rfl

theorem twice_ok {p : Skin.Call K n r l} (hp : Computes p P none t b)
    {U : Pack K n r} {v : Wt n} {x : Alphabet K l} (hx : Distinct x)
    (h : ∃ a, law (view U) (pick a)) :
    (twice p).Gives l (x,U,v) (b+b) (50*(n+1)+t+t+217)
      (fun y => Seal (view U) v y.1 y.2) := by
  obtain ⟨a,ha⟩ := maximum v h
  have hh (a) (ha : Aim (law (view U)) v a 0) : Feeds P (view U) v a 0 := by
    simpa only [Feeds,mul_zero] using ha
  have hi := hp.run x U v a (fun _ => false) 0 hx le_rfl (hh a ha) trivial
  apply Jet.Gives.loosen (Jet.Gives.input beginMsgCode
    (x:=(x,U,v)) (Jet.Gives.link hi.carry (s:=100+(t+2+100)+3) ?_)) _ (le_refl _)
  · rintro ⟨m,d⟩ ⟨hm,hd⟩
    change m = (x,U,v,fun _ => false,0) at hm
    subst m
    simp only [Answers,mul_zero] at hd
    have he := hd.valid.optimal ha (represented (view U)) hd.basis
    have hj := hp.run x U v d.1 d.1 0 hx le_rfl (hh d.1 he) trivial
    apply Jet.Gives.input againMsgCode
    apply Jet.Gives.applyB saveCode hj.carry
    rintro ⟨m,e⟩ ⟨hm,hg⟩
    change m = (x,U,v,d.1,0) at hm
    subst m
    simp only [Answers,mul_zero] at hg
    refine ⟨he.live,hg.valid.exact rfl,fun i j hu => ?_⟩
    have hc := (hg.valid.checks rfl).all i j hu
    simpa [Flag.slack,save] using hc
  · omega

end WLMI.Skin.Split
end

/-! # Choosing the call width from the number of outliers -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Split
open Function Model Model.Build LV WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m l t b c q r s a u v g j k J : ℕ}
  {P Q : Policy} {ρ : ℝ}

open Finset
variable {D : ℕ} {w : Wt n}
def test (j : ℕ) (x : Skin.Message K n D l) := decide (number x.2.2.1 x.2.2.2.2 ≤ (2:ℝ)^j)

@[simp] theorem test_ok (j : ℕ) (z : Alphabet K l) (A : Pack K n D) (h : Colors n) :
    test j (z,A,w,h,ρ) = true ↔ (outliers w ρ).card ≤ 2^j := by
  simp only [test,decide_eq_true_eq,number_eq]
  norm_cast

def testCode (j : ℕ) : Build K (@test K n D l j) (500*(n+1)+20*j) := by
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

mirror_code WLMI.Skin.Split.testCode

structure Responsive (p : Skin.Return K n D l) (P : Policy) (g s t r b : ℕ) : Prop where
  run : ∀ z A (w : Wt n) a h ρ, Distinct z → 0 ≤ ρ → Feeds P (view A) w a ρ →
    Admits (Option.some g) ρ w → (outliers w ρ).card ≤ s →
    p.Gives l (z,A,w,h,ρ) b (t+2*((outliers w ρ).card+1)*r) (fun y => Advance P (view A) w a h ρ (showCut y))

def Adaptive (n D l : ℕ) (P : Policy)
    (g t r b c : ℕ) :=
  Realizer (fun p : ∀ o : Twin.World, Skin.Return o.El n D l => coherent% p) fun p => ∀ o,
      Responsive (p o) P g n t r b ∧ (p o).cost ≤ c

def selector_aux (hn : 0 < n) (hc : ∀ s, 0 < s → s ≤ n →
    CutBound n D l P (Option.some g) s (t+s*r) b c) (j : ℕ) :
    Realizer (fun p : ∀ o : Twin.World, Skin.Return o.El n D l => coherent% p) fun p => ∀ o,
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
          (t+dispatchTime n j + 2*((outliers w ρ).card+1)*r) (fun y => Advance P (view A) w a h ρ (showCut y)) := by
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
    CutBound n D l P (Option.some g) s (t+s*r) b c) :
    Adaptive n D l P g (t+dispatchTime n J) r b ((J+1)*(c+1)) := by
  let packet := selector_aux hn hc J
  let p := packet.program
  have ep : coherent% p := packet.joint
  have hh := packet.cert
  refine ⟨p,ep,fun o => ?_⟩
  obtain ⟨hp,ht⟩ := hh o
  exact ⟨⟨fun z A w a h ρ hz hr ha hw hu => hp.run z A w a h ρ hz hr ha hw (hu.trans hJ)⟩,ht⟩

end WLMI.Skin.Split
end

/-! # Random initialization and return to the original matrices -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Final
open Function LV Model Model.Build WLMI.Flag Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r R l a t u b v J : ℕ}

def needed (n R l a t : ℕ) := openFee n R a l+50*(n+1)+2*t+300

mirror_code WLMI.Skin.decodeCode
mirror_code WLMI.Skin.Final.initCode
mirror_code WLMI.Skin.Final.widenCode
mirror_record WLMI.Skin.Final.Candidate
mirror_code WLMI.Skin.Final.Candidate.limit
mirror_code WLMI.Skin.Final.startCode
mirror_code WLMI.Skin.Split.beginMsgCode
mirror_code WLMI.Skin.Split.saveCode
mirror_code WLMI.Skin.Split.againMsgCode
mirror_code WLMI.Skin.Split.twice

def submitOne {P : Policy} (T : Kit K n r a) (hr : r ≤ R)
    (p : Skin.Call K n R l) (hp : Split.Computes p P none t b) (hc : p.cost ≤ t) :
    Candidate K r n l (n+(b+b)) (needed n R l a t) := by
  refine ⟨(randomize (startCode T R)).link (Split.twice p),?_,?_⟩
  · rw [Jet.cost_link,Split.twice_cost,cost_randomize]
    unfold needed openFee; ring_nf; omega
  intro z v f hz ha hb
  apply Jet.Gives.loosen (Jet.Gives.link (start_ok (v:=v) T R hz ha hb)
    (s:=50*(n+1)+t+t+217) ?_) _ (le_refl _)
  · rintro _ ⟨x,hx,rfl⟩
    have hu : ∃ c, law (view (widen R (initial v.1 v.2.1 x))) (pick c) := by
      rw [view_widen hr]; exact ready hx ha hb
    apply (Split.twice_ok (v:=v.2.2) hp hz hu).weaken _ le_rfl le_rfl
    intro y hy
    rw [view_widen hr] at hy
    exact restore hx hy
  · unfold needed; omega

mirror_code WLMI.Skin.Final.submitOne

def submit {P : Policy} (T : ∀ o : Twin.World, Kit o.El n r a) (eT : coherent% T)
    (hr : r ≤ R) (C : Split.CallBound n R l P none t b t) :
    {p : ∀ o : Twin.World, Candidate o.El r n l (n+(b+b)) (needed n R l a t) // coherent% p} := by
  let packet := C
  let p := packet.program
  have ep : coherent% p := packet.joint
  have hp := packet.cert
  refine ⟨fun o => submitOne (T o) hr (p o) (hp o).1 (hp o).2,?_⟩
  together [ep,eT]

end WLMI.Skin.Final
end

/-! # Interfaces for the operations on one projection level -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Split
open Function Model Model.Build LV WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m l t b c q r s a u v g j k J : ℕ}
  {P Q : Policy} {ρ : ℝ}

abbrev Round (K : Type) (n r l : ℕ) := Skin.Message K n r l × Price n
abbrev Opened (K : Type) (n r : ℕ) := ℝ × Cut K n r
abbrev Life (K : Type) (n r : ℕ) := Cut K n r × Colors n × ℝ × ℝ
abbrev Kept (K : Type) (n r l : ℕ) := Alphabet K l × Life K n r
abbrev Both (K : Type) (n r l : ℕ) := Kept K n r l × Kept K n r l
abbrev Ending (K : Type) (n r l : ℕ) := (Round K n r l × Both K n r l) ⊕ Memo n
abbrev New (K : Type) (n r l : ℕ) := Round K n r l × Opened K n r
abbrev Pending (K : Type) (n r l : ℕ) := New K n r l × Target n

def showRound (x : Round K n r l) : Flag.Round K n l :=
  ((x.1.1,view x.1.2.1,x.1.2.2),x.2)
def showNew (x : New K n r l) : Flag.New K n l :=
  (showRound x.1,x.2.1,showCut x.2.2)
def showPending (x : Pending K n r l) : Flag.Pending K n l := (showNew x.1,x.2)

def Normal (P : Policy) (a : Colors n) (x : Round K n r l) :=
  Flag.Normal P a (showRound x)
def Finishes (P : Policy) (a : Colors n) (x : Round K n r l) :=
  Flag.Finishes P a (showRound x)
def prepared (P : Policy) (k : ℕ) (a : Colors n) (x : New K n r l) :=
  Flag.prepared P k a (showNew x)
def decided (P : Policy) (k J g : ℕ) (a : Colors n) (x : Pending K n r l) :=
  Flag.decided P k J g a (showPending x)

def life (P : Policy) (y : Cut K n r) (h : Colors n) (τ : ℝ) : Life K n r :=
  (y,h,2^P.error*τ,2^P.margin*τ)
def renew (p u : Price n) (z : Cut K n r) : Cut K n r := (z.1,rewriteNote p u z.2)
def offerTo (x : Pending K n r l) : Skin.Message K n r l :=
  let m := x.1.1.1
  (m.1,x.1.2.2.1,m.2.2.1-diff x.2.2.1,m.2.2.2.1,x.2.2.2)
def recordFor (P : Policy) (x : New K n r l) (y : Cut K n r) :=
  (x.1.1.1,life P y x.1.1.2.2.2.1 x.1.1.2.2.2.2)

structure Tools (K : Type) [Field K] [DecidableEq K] (n r l : ℕ) (P : Policy)
    (k J g t b : ℕ) where
  initial : Jet K (Round K n r l) (Price n × Fit n)
  plot : Jet K (New K n r l) (Pending K n r l)
  sew : Jet K (Kept K n r l × Memo n) (Memo n)
  combine : ∀ {X : Type}, Build K (fun z : Price n × Price n × X × Notes (Fin n) =>
    (z.2.2.1,rewriteNote z.1 z.2.1 z.2.2.2)) t
  init_ok : ∀ a x, Normal P a x → initial.Gives l x b t
    (fun y => Flat y.1 x.2 ∧ Aligned (law (view x.1.2.1)) y.1 ∧ Fits y.1 x.1.2.2.1 k J y.2)
  plot_ok : ∀ a x, prepared P k a x → plot.Gives l x b t
    (fun y => y.1.1 = x.1 ∧ decided P k J g a y)
  sew_ok : ∀ {s : Alphabet K l} {A : Family K n} {w : Wt n} {a h : Colors n} {ρ τ : ℝ} {z : Cut K n r} {d},
    Distinct s → Advance P A w a h ρ (showCut z) → 0 ≤ τ → τ ≤ ρ → Answers P (view z.1) w a h τ d →
      sew.Gives l ((s,life P z h τ),d) b t (Answers P A w a h τ)
  paid : initial.cost ≤ t ∧ plot.cost ≤ t ∧ sew.cost ≤ t
  base : 10000*(n+1)+100*(P.error+P.margin) ≤ t

variable (T : Tools K n r l P k J g t b)

def restore : Jet K (Both K n r l × Memo n) (Memo n) :=
  ((T.sew.input (Build.pair (atom .fst).proj₂ (atom .snd))).carry).link
    (T.sew.input (Build.pair (atom .fst).proj₁.proj₁ (atom .snd)))

theorem restore_paid : (restore T).cost ≤ 3*t := by
  simp only [restore,Jet.cost_link,Jet.cost_carry,Jet.cost_input]
  have := T.paid.2.2
  have := T.base
  omega

def doneStage (P : Policy) (a : Colors n) (x : Round K n r l) (y : Ending K n r l) :=
  ∃ d, y = .inr d ∧ Finishes P a x d

def continues (T : Tools K n r l P k J g t b) (a : Colors n) (x : Round K n r l) (s : ℕ)
    (y : Ending K n r l) :=
  ∃ u d, y = .inl (u,d) ∧ Normal P a u ∧ potential u.2+k+1 ≤ potential x.2 ∧
    s ≤ 2*Ball.quota J*(potential x.2-potential u.2) ∧
    ∀ z, Finishes P a u z → (restore T).Gives l (d,z) (2*b) (3*t) (Finishes P a x)

end WLMI.Skin.Split
end

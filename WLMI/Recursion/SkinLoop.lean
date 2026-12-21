import WLMI.Recursion.SkinTools

/-! # The first cut in an iteration -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Split
open Function Model Model.Build LV WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m l t b c q r s a u v g j k J : ℕ}
  {P Q : Policy} {ρ : ℝ}

abbrev Prepared (K : Type) (n r l : ℕ) := Price n × Price n × Skin.Message K n r l

def ask (p : Price n) (x : Skin.Message K n r l) (v : Fit n) : Prepared K n r l :=
  (p,v.1,x.1,x.2.1,x.2.2.1-diff v.1,x.2.2.2.1,max v.2 x.2.2.2.2)

def askCode : Build K (fun z : Round K n r l × Price n × Fit n => ask z.2.1 z.1.1 z.2.2)
    (1000*(n+1)) := by
  apply Build.limit
  · let r := atom (.fst (X:=Round K n r l) (Y:=Price n × Fit n)) (K:=K)
    let m := r.proj₁
    let w := (pair m.proj₂.proj₂.proj₁ (atom .snd).proj₂.proj₁).seq residualCode
    let d := (pair (atom .snd).proj₂.proj₂ m.proj₂.proj₂.proj₂.proj₂).seq maxR
    exact pair (atom .snd).proj₁ (pair (atom .snd).proj₂.proj₁
      (pair m.proj₁ (pair m.proj₂.proj₁ (pair w (pair m.proj₂.proj₂.proj₂.proj₁ d)))))
  · omega

variable (T : Tools K n r l P k J g t b)

def afterCode : Build K (fun z : Prepared K n r l × Cut K n r =>
    (z.1.2.2.2.2.2.2,renew z.1.1 z.1.2.1 z.2)) (100+t) := by
  apply Build.limit
  · exact pair (atom .fst).proj₂.proj₂.proj₂.proj₂.proj₂.proj₂
      ((pair (atom .fst).proj₁ (pair (atom .fst).proj₂.proj₁ (atom .snd))).seq T.combine)
  · omega

def prep : Jet K (Round K n r l) (Prepared K n r l) := T.initial.carry.applyB askCode
def runCut (p : Skin.Return K n r l) : Jet K (Prepared K n r l) (Opened K n r) :=
  (p.input (atom .snd).proj₂).carry.applyB (afterCode T)
def openStage (p : Skin.Return K n r l) : Jet K (Round K n r l) (New K n r l) :=
  ((prep T).link (runCut T p)).carry

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_code WLMI.LV.Jet.back
mirror_code WLMI.LV.Jet.nest
mirror_record WLMI.Skin.Split.Tools
mirror_code WLMI.Skin.Split.restore
mirror_code WLMI.Skin.Split.afterCode
mirror_code WLMI.Skin.Split.runCut
mirror_code WLMI.Skin.Split.askCode
mirror_code WLMI.Skin.Split.prep
mirror_code WLMI.Skin.Split.openStage

theorem opening_ok {a b' c : ℕ}
    {p : Skin.Return K n r l}
    (hp : Reduces p P none (min n (k*Ball.quota J)) a b') (hc : p.cost ≤ c) :
    (openStage T p).cost ≤ 2*t+c ∧
    ∀ i x, Normal P i x → (openStage T p).Gives l x (b+b') (3*t+a)
        (fun y => y.1 = x ∧ prepared P k i y) := by
  have ht := T.base
  constructor
  · simp only [openStage,Jet.cost_carry,Jet.cost_link,prep,Jet.cost_applyB,runCut,Jet.cost_input]
    have := T.paid.1; omega
  intro i x hx
  obtain ⟨⟨z,A,w,h,τ⟩,u⟩ := x
  let x : Round K n r l := ((z,A,w,h,τ),u)
  obtain ⟨hz,hτ,hu,hi⟩ := hx
  have hx : Normal P i x := ⟨hz,hτ,hu,hi⟩
  let R := fun y : Opened K n r => prepared P k i (x,y)
  have ha := (T.init_ok i x hx).carry
  have hd := Jet.Gives.applyB askCode ha (Q:=fun y => ∃ p v, Flat p u ∧ Aligned (law (view A)) p ∧ Fits p w k J v ∧
      y = ask p (z,A,w,h,τ) v) (by
    rintro ⟨e,v⟩ ⟨he,hv⟩
    change e = x at he
    subst e
    exact ⟨v.1,v.2,hv.1,hv.2.1,hv.2.2,rfl⟩)
  have hc' : ∀ y, (∃ p v, Flat p u ∧ Aligned (law (view A)) p ∧ Fits p w k J v ∧ y = ask p (z,A,w,h,τ) v) →
      (runCut T p).Gives l y b' (4+a+3+2+(100+t)) R := by
    rintro y ⟨p,v,hpu,hap,hv,rfl⟩
    have hv' : τ ≤ max v.2 τ := le_max_right _ _
    have ho : (outliers (w-diff v.1) (max v.2 τ)).card ≤ min n (k*Ball.quota J) :=
      le_min ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
        ((threshold_mono _ (le_max_left ..)).trans hv.exceptions)
    have hq := hp.run z A (w-diff v.1) i h (max v.2 τ) hz (hτ.trans hv')
      ((Feeds.shift hi hap hv.plain).loosen hv') trivial ho
    apply Jet.Gives.applyB (afterCode T) (Jet.Gives.input (atom .snd).proj₂
      (x:=ask p (z,A,w,h,τ) v) hq).carry
    rintro ⟨y,s⟩ ⟨hy,hs⟩
    change y = ask p (z,A,w,h,τ) v at hy
    subst y
    have hy := start_valid hv hτ hap hs
    exact ⟨hx,hy.valid,fun i j he => hpu i j (hy.refines i j he),hy.allowed,
      fun h' x hf => hy.hard h' x (fun i j he => hf i j (hpu i j he))⟩
  apply (hd.link hc').carry.weaken _ (by omega) le_rfl
  rintro ⟨y,v⟩ ⟨hy,hv⟩
  change y = x at hy
  subst y
  exact ⟨rfl,hv⟩

end WLMI.Skin.Split
end

/-! # Paying jointly for the two return steps -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Split
open Function Model Model.Build LV WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m l t b c q r s a u v g j k J : ℕ}
  {P Q : Policy} {ρ : ℝ}

def again (P : Policy) (x : Pending K n r l) (c : Cut K n r) : Ending K n r l :=
  let m := x.1.1.1
  let y := renew x.1.2.2.2.1 x.2.2.1 c
  .inl (((m.1,y.1,m.2.2),y.2.1),recordFor P x.1 x.1.2.2, recordFor P x.1 y)

variable (T : Tools K n r l P k J g t b)
  {A : Family K n} {w : Wt n} {a h : Colors n} {d : Memo n} {τ σ : ℝ}
  {u₀ v₀ : Cut K n r}

theorem two_steps {s : Alphabet K l} (hz : Distinct s) (h₁ : Advance P A w a h ρ (showCut u₀))
    (h₂ : Advance P (view u₀.1) w a h σ (showCut v₀))
    (hτ : 0 ≤ τ) (hρ : τ ≤ ρ) (hσ : τ ≤ σ)
    (hd : Answers P (view v₀.1) w a h τ d) :
    (restore T).Gives l (((s,life P u₀ h τ),(s,life P v₀ h τ)),d) (2*b) (3*t) (Answers P A w a h τ) := by
  have hi := (Jet.Gives.input (Build.pair (atom .fst).proj₂ (atom .snd))
    (x:=(((s,life P u₀ h τ),(s,life P v₀ h τ)),d)) (T.sew_ok hz h₂ hτ hσ hd)).carry
  unfold restore
  rw [two_mul]
  have ht := T.base
  refine (hi.link (q:=T.sew.input (Build.pair (atom .fst).proj₁.proj₁ (atom .snd)))
    (s:=20+t) (b:=b) (R:=Answers P A w a h τ) ?_).loosen (by omega) le_rfl
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x = (((s,life P u₀ h τ),(s,life P v₀ h τ)),d) at hx
  subst x
  exact (Jet.Gives.input (Build.pair (atom .fst).proj₁.proj₁ (atom .snd))
    (x:=((((s,life P u₀ h τ),(s,life P v₀ h τ)),d),y))
    (T.sew_ok hz h₁ hτ hρ hy)).loosen (by omega) le_rfl

def supportAt (x : Pending K n r l) :=
  (outliers (offerTo x).2.2.1 (offerTo x).2.2.2.2).card

variable {y : Pending K n r l} {c : Cut K n r}

theorem decided.again (hc : decided P k J g a y) (he : y.2.1 = false)
    (hr : Advance P (view (offerTo y).2.1) (offerTo y).2.2.1 a (offerTo y).2.2.2.1
      (offerTo y).2.2.2.2 (showCut c)) :
    continues T a y.1.1 (supportAt y) (again P y c) := by
  obtain ⟨⟨⟨⟨z,A,w,h,τ⟩,p⟩,ρ,s⟩,v⟩ := y
  obtain ⟨⟨⟨hz,ht,_,ha⟩,ho⟩,hv⟩ := hc
  change OpenOK P k (view A) w a h τ p (ρ,showCut s) at ho
  change Advance P (view s.1) (w-diff v.2.1) a h v.2.2 (showCut c) at hr
  have hu := hr.renew ho.valid.info.1 hv.plain
  let u := renew s.2.1 v.2.1 c
  obtain ⟨hτ,hq⟩ := hv.step he
  obtain ⟨hb,hs⟩ := hq u.2.1 u.2.2.1 (lex_pre _ _) hu.info.2.1 hu.info.2.2
  refine ⟨((z,u.1,w,h,τ),u.2.1),_,rfl,⟨hz,ht,hu.info.1,hu.feed (ho.valid.feed ha)⟩,hb,hs,?_⟩
  intro d hd
  exact two_steps T hz ho.valid hu ht ho.allowed hτ.le hd

def last (P : Policy) (x : Pending K n r l) (d : Memo n) : Kept K n r l × Memo n :=
  (recordFor P x.1 x.1.2.2,renewD x.1.2.2.2.1 x.2.2.1 d)

theorem decided.finish (hc : decided P k J g a y) (he : y.2.1 = true)
    (hd : Answers P (view (offerTo y).2.1) (offerTo y).2.2.1 a (offerTo y).2.2.2.1
      (offerTo y).2.2.2.2 d) :
    T.sew.Gives l (last P y d) b t (Finishes P a y.1.1) := by
  obtain ⟨⟨⟨⟨z,A,w,h,τ⟩,p⟩,ρ,s⟩,v⟩ := y
  obtain ⟨⟨⟨hz,ht,_,_⟩,ho⟩,hv⟩ := hc
  change OpenOK P k (view A) w a h τ p (ρ,showCut s) at ho
  change Answers P (view s.1) (w-diff v.2.1) a h v.2.2 d at hd
  have heq : v.2.2 = τ := hv.finish he
  rw [heq] at hd
  have hh : Answers P (view s.1) w a h τ (renewD s.2.1 v.2.1 d) :=
    Success.restore hd ho.valid.info.1 hv.plain (represented _)
  exact T.sew_ok hz ho.valid ht ho.allowed hh

end WLMI.Skin.Split
end

/-! # Programs for the two ways to leave a scale -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Split
open Function Model Model.Build LV WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m l t b c q r s a u v g j k J : ℕ}
  {P Q : Policy} {ρ : ℝ}

variable (T : Tools K n r l P k J g t b)

def lifeCode (P : Policy) :
    Build K (fun z : Cut K n r × Colors n × ℝ => life P z.1 z.2.1 z.2.2)
    (60+20*P.error+20*P.margin) := by
  apply Build.limit
  · exact pair (atom .fst) (pair (atom .snd).proj₁ (pair
      ((atom .snd).proj₂.seq (liftPriceCode _)) ((atom .snd).proj₂.seq (liftPriceCode _))))
  · omega

def offerToCode : Build K (@offerTo K n l r) (700*(n+1)) := by
  apply Build.limit
  · let x := atom (.fst (X:=New K n r l) (Y:=Target n)) (K:=K)
    let m := x.proj₁.proj₁
    let w := (pair m.proj₂.proj₂.proj₁ (atom .snd).proj₂.proj₁).seq residualCode
    exact pair m.proj₁ (pair x.proj₂.proj₂.proj₁
      (pair w (pair m.proj₂.proj₂.proj₂.proj₁ (atom .snd).proj₂.proj₂)))
  · omega

def recordForCode (P : Policy) :
    Build K (fun z : New K n r l × Cut K n r => recordFor P z.1 z.2)
      (200+20*P.error+20*P.margin) := by
  apply Build.limit
  · apply pair (atom .fst).proj₁.proj₁.proj₁
    apply Build.seq (q:=lifeCode P) (f:=fun z : New K n r l × Cut K n r =>
      (z.2,z.1.1.1.2.2.2.1,z.1.1.1.2.2.2.2)); chrom
  · omega

def lastCodeD (T : Tools K n r l P k J g t b) :
    Build K (fun z : Pending K n r l × Memo n => last P z.1 z.2) (2*t) := by
  apply Build.limit
  · let x := atom (.fst (X:=Pending K n r l) (Y:=Memo n)) (K:=K)
    let a := (pair x.proj₁ x.proj₁.proj₂.proj₂).seq (recordForCode P)
    let r := (pair x.proj₁.proj₂.proj₂.proj₂.proj₁ (pair x.proj₂.proj₂.proj₁
      (atom .snd))).seq (T.combine (X:=Colors n))
    exact pair a r
  · have := T.base; omega

def joinEnd (P : Policy) (x : Pending K n r l) (y : Cut K n r) : Ending K n r l :=
  .inl (((x.1.1.1.1,y.1,x.1.1.1.2.2),y.2.1),recordFor P x.1 x.1.2.2,recordFor P x.1 y)

def joinCode (P : Policy) : Build K (fun z : Pending K n r l × Cut K n r =>
    joinEnd P z.1 z.2) (1000+40*(P.error+P.margin)) := by
  apply Build.limit
  · unfold joinEnd
    apply Build.left; apply pair
    · chrom
    · let x := atom (.fst (X:=Pending K n r l) (Y:=Cut K n r)) (K:=K)
      exact pair ((pair x.proj₁ x.proj₁.proj₂.proj₂).seq (recordForCode P))
        ((pair x.proj₁ (atom .snd)).seq (recordForCode P))
  · omega

def againCode (T : Tools K n r l P k J g t b) :
    Build K (fun z : Pending K n r l × Cut K n r => again P z.1 z.2) (2*t) := by
  apply Build.limit
  · let x := atom (.fst (X:=Pending K n r l) (Y:=Cut K n r)) (K:=K)
    let r := (pair x.proj₁.proj₂.proj₂.proj₂.proj₁ (pair x.proj₂.proj₂.proj₁ (atom .snd))).seq
      (T.combine (X:=Pack K n r))
    exact (pair x r).seq (joinCode P)
  · have := T.base; omega

def terminal : Build K (fun z : Pending K n r l => z.2.1) 4 := (atom .snd).proj₁

def backupD : Build K (fun x : Round K n r l => (x.1.2.2.2.1,x.2,x.2,x.2)) 100 := by
  apply Build.limit; chrom; decide

def report : Build K (fun z : Memo n => (Sum.inr z : Ending K n r l)) 10 := by
  apply Build.limit; exact Build.right (atom .copy); decide

def finish (p : Skin.Call K n r l) (q : Skin.Return K n r l) :
    Jet K (Pending K n r l) (Ending K n r l) :=
  Jet.branch terminal
    ((((p.input offerToCode).carry.applyB (lastCodeD T)).link T.sew).applyB report)
    ((q.input offerToCode).carry.applyB (againCode T))

@[simp] theorem cost_finish (p : Skin.Call K n r l) (q : Skin.Return K n r l) :
    (finish T p q).cost = p.cost+T.sew.cost+1+q.cost+1 := by
  simp only [finish,Jet.cost_branch,Jet.cost_applyB,Jet.cost_link,Jet.cost_carry,Jet.cost_input]

end WLMI.Skin.Split
end

/-! # Termination versus another successful refinement -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Split
open Function Model Model.Build LV WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m l t b c q r s a u v g j k J : ℕ}
  {P Q : Policy} {ρ : ℝ}

variable (T : Tools K n r l P k J g t b)
  {p : Skin.Call K n r l} {q₀ : Skin.Return K n r l} {x : Pending K n r l}
  {i : Colors n} {d e f W : ℕ}

theorem on_finish (hp : Computes p P (some g) a d)
    (hc : decided P k J g i x) (he : x.2.1 = true) :
    (finish T p q₀).Gives l x (d+b) (4*t+a) (doneStage P i x.1.1) := by
  have hv := Flag.decided.valid hc
  have hx := hp.run _ (offerTo x).2.1 _ _ (offerTo x).2.2.2.1 _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  have hy := (Jet.Gives.input offerToCode (x:=x) hx).carry
  have ha := hy.applyB (lastCodeD T) (Q:=fun z =>
    T.sew.Gives l z b t (Finishes P i x.1.1)) (by
      rintro ⟨y,d⟩ ⟨hy,hd⟩
      change y = x at hy
      subst y
      exact decided.finish T hc he hd)
  unfold finish
  have := T.base
  apply Jet.Gives.loosen (Jet.branch_ok terminal _ _ _
    (t:=700*(n+1)+a+3+2+2*t+t+7+10) ?_) (by omega) le_rfl
  simp only [he,ite_true]
  apply Jet.Gives.applyB report (ha.link (q:=T.sew) (R:=Finishes P i x.1.1) fun _ hs => hs)
  exact fun y hy => ⟨y,rfl,hy⟩

theorem on_again (hq : Responsive q₀ P g n u W v)
    (hc : decided P k J g i x) (he : x.2.1 = false) :
    (finish T p q₀).Gives l x v (4*t+u+2*(supportAt x+1)*W)
      (continues T i x.1.1 (supportAt x)) := by
  have hv := Flag.decided.valid hc
  have hx := hq.run _ (offerTo x).2.1 _ _ (offerTo x).2.2.2.1 _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  have hy := (Jet.Gives.input offerToCode (x:=x) hx).carry
  unfold finish
  have := T.base
  apply Jet.Gives.loosen (Jet.branch_ok terminal _ _ _
    (t:=700*(n+1)+(u+2*(supportAt x+1)*W)+3+2+2*t) ?_) (by omega) le_rfl
  simp only [he,Bool.false_eq_true,ite_false]
  apply Jet.Gives.applyB (againCode T) hy
  rintro ⟨y,d⟩ ⟨hy,hd⟩
  change y = x at hy
  subst y
  exact decided.again T hc he hd

def proceeds (T : Tools K n r l P k J g t b) (i : Colors n) (x : Round K n r l)
    (a u W : ℕ) (y : Ending K n r l) (s : ℕ) :=
  (doneStage P i x y ∧ s ≤ 6*t+a) ∨
    ∃ z, continues T i x z y ∧ s ≤ 6*t+u+2*(z+1)*W

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_code WLMI.Skin.Split.terminal
mirror_code WLMI.Skin.Split.lifeCode
mirror_code WLMI.Skin.Split.recordForCode
mirror_code WLMI.Skin.Split.joinCode
mirror_code WLMI.Skin.Split.againCode
mirror_code WLMI.Skin.Split.backupD
mirror_code WLMI.Skin.Split.lastCodeD
mirror_code WLMI.Skin.Split.offerToCode
mirror_code WLMI.Skin.Split.report
mirror_code WLMI.Skin.Split.finish

theorem closing_ok (hp : Computes p P (some g) a d) (hc : p.cost ≤ c)
    {q : Skin.Return K n r l} (hq : Responsive q P g n u W v) (he : q.cost ≤ e) :
    (T.plot.link (finish T p q)).cost ≤ 3*t+c+e ∧
      ∀ i x, prepared P k i x → (T.plot.link (finish T p q)).Does l x (b+(d+b+v))
        (proceeds T i x.1 a u W) := by
  constructor
  · simp only [Jet.cost_link,cost_finish]
    have := T.paid; have := T.base; omega
  intro i y hy
  apply Jet.Does.link (T.plot_ok i y hy)
  rintro ⟨x,z⟩ s ⟨⟨hx,hz⟩,hs⟩
  change x.1 = y.1 at hx
  rw [← hx]
  have := T.base
  cases hb : z.1 with
  | true =>
    have hm := on_finish (q₀:=q) T hp hz hb
    apply Jet.Does.loosen (Jet.Does.weaken hm ?_) (by omega)
    rintro w t' ⟨hw,ht⟩
    exact .inl ⟨hw,by omega⟩
  | false =>
    have hm := on_again (p:=p) T hq hz hb
    apply Jet.Does.loosen (Jet.Does.weaken hm ?_) (by omega)
    rintro w t' ⟨hw,ht⟩
    exact .inr ⟨supportAt (x,z),hw,by omega⟩

end WLMI.Skin.Split
end

/-! # A complete level, charged to the change of the class potential -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Split
open Function Model Model.Build LV WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m l t b c q r s a u v g j k J : ℕ}
  {P Q : Policy} {ρ : ℝ}

variable (T : Tools K n r l P k J g t b)
  {A W d e f z : ℕ} {x : Round K n r l} {i : Colors n}

def rank (k : ℕ) (x : Round K n r l) := Flag.rank k (showRound x)
def bank (k J t A a u W : ℕ) (x : Round K n r l) :=
  Flag.bank k J (3*t) (3*t+A) (6*t) a u W (showRound x)

theorem step_pay {w : Ending K n r l} {s m : ℕ}
    (hs : s ≤ 3*t+A) (hp : proceeds T i x a u W w m) :
    Jet.credit (Normal P i) (rank k) (bank k J t A a u W) (Finishes P i)
      (restore T) l (2*b) (3*t) x w (4+s+2+1+m) := by
  rcases hp with ⟨⟨y,rfl,hd⟩,ht⟩|⟨q,⟨y,d,rfl,hn,hk,hq,hg⟩,ht⟩
  · exact ⟨hd,le_trans (by omega) Flag.pays_end⟩
  · refine ⟨hn,Flag.rank_drop (x:=showRound x) (y:=showRound y) hk,?_,hg⟩
    exact le_trans (b:=10+(3*t+A)+6*t+u+2*(q+1)*W+3*t+bank k J t A a u W y)
      (by omega) (Flag.pays_next (x:=showRound x) (y:=showRound y) hk hq)

def fromZero : Build K (fun z : Skin.Message K n r l => (z,(fun _ => (0:ℝ) : Price n)))
    (50*(n+1)) := by
  apply Build.limit
  · exact pair (atom .copy) (colorTable (f:=fun _ : Skin.Message K n r l =>
      fun _ : Color (Fin n) => (0:ℝ)) (atom .zero))
  · ring_nf; omega

def levelTime (n J k t A a u W : ℕ) :=
  callTime n J k (3*t) (3*t+A) (6*t) a u W + 10*rounds n J k
def levelTape (n J k t c e f : ℕ) :=
  1+rounds n J k*(9*t+c+e+f)

mirror_code WLMI.Skin.Split.fromZero

def combine (T₀ : ∀ o : Twin.World, Tools o.El n r l P k J g t b) (eT : coherent% T₀) (hj : n+n ≤ 2^J)
    (hop : CutBound n r l P none (min n (k*Ball.quota J)) A d c)
    (h₁ : CallBound n r l P (some g) a z e)
    (h₂ : Adaptive n r l P g u W v f) :
    CallBound n r l P none (levelTime n J k t A a u W)
      (rounds n J k*(b+d+(b+(z+b+v))+2*b)) (levelTape n J k t c e f) := by
  let packet := hop
  let p₀ := packet.program
  have ep : coherent% p₀ := packet.joint
  have hp₀ := packet.cert
  let packet := h₁
  let a₁ := packet.program
  have e₁ : coherent% a₁ := packet.joint
  have h₁ := packet.cert
  let packet := h₂
  let a₂ := packet.program
  have e₂ : coherent% a₂ := packet.joint
  have h₂ := packet.cert
  refine ⟨fun o => (Jet.nest ((openStage (T₀ o) (p₀ o)).link
    ((T₀ o).plot.link (finish (T₀ o) (a₁ o) (a₂ o)))) (restore (T₀ o)) backupD
    (rounds n J k)).input fromZero,?_,fun o => ?_⟩
  · together [eT,ep,e₁,e₂]
  let T := T₀ o
  let p := openStage T (p₀ o)
  let q := T.plot.link (finish T (a₁ o) (a₂ o))
  obtain ⟨hp,hf⟩ := opening_ok T (hp₀ o).1 (hp₀ o).2
  obtain ⟨hq,hc⟩ := closing_ok T (h₁ o).1 (h₁ o).2 (h₂ o).1 (h₂ o).2
  let op := p.link q
  let y := Jet.nest op (restore T) backupD (rounds n J k)
  change Computes (y.input fromZero) _ _ _ _ ∧ (y.input fromZero).cost ≤ _
  refine ⟨⟨?_⟩,?_⟩
  · intro z₀ A₀ w i h τ hz ht ha _
    let x : Round o.El n r l := ((z₀,A₀,w,h,τ),fun _ => 0)
    have hi : Normal P i x := ⟨hz,ht,neutral _,ha⟩
    have hd : ∀ x, Normal P i x → op.Does l x (b+d+(b+(z+b+v)))
        (Jet.credit (Normal P i) (rank k) (bank k J t A a u W) (Finishes P i)
          (restore T) l (2*b) (3*t) x) := by
      intro x hx
      apply Jet.Does.link (hf i x hx)
      rintro ⟨y,d⟩ s ⟨⟨hh,hy⟩,hs⟩
      change y = x at hh
      subst y
      apply Jet.Does.weaken (hc i (x,d) hy)
      intro w m hw
      exact step_pay T hs hw
    obtain ⟨hr,hb⟩ := initial_budget (x:=showRound x) (k:=k) (t:=3*t)
      (A:=3*t+A) (U:=6*t) (a:=a) (u:=u) (r:=W) hj
    have hm := Jet.nest_ok backupD hd hi hr
    have hc' := Jet.Gives.input fromZero (x:=(z₀,A₀,w,h,τ)) hm
    exact hc'.loosen (by unfold levelTime bank; omega) le_rfl
  · simp only [Jet.cost_input,y,Jet.cost_nest,op,levelTape]
    rw [Jet.cost_link]
    change p.cost ≤ _ at hp
    change q.cost ≤ _ at hq
    have := restore_paid T
    have := T.base
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

end WLMI.Skin.Split
end

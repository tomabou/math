import WLMI.Weights.EndStep

/-! # Executing the two possible endings and recording a return frame -/
noncomputable section
namespace WLMI.Flag
open LV Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {n k l J t : ℕ}

def returnFee (n t : ℕ) := 90000*(n+1)^2+2*t

def undoCode (T : Glass K n t) :
    Build K (fun z : Both K n × Memo n => undo z) (returnFee n t) := by
  apply Build.limit
  · exact (pair (atom .fst).proj₁ ((pair (atom .fst).proj₂ (atom .snd)).seq
      (graftCode T))).seq (graftCode T)
  · unfold returnFee; ring_nf; omega

def planInput (f : Families K n J) (D k : ℕ) :
    Build K (fun x : New K n l => (x,plan D f J (k+1) (place x)))
    (200+(J+1)*planFee n J D) := by
  apply Build.limit
  · apply pair
    · chrom
    · apply Build.seq (q:=planCode D f J (k+1)) (f:=@place K n l)
      unfold place; chrom
  · omega

def offerToCode : Build K (@offerTo K n l) (700*(n+1)) := by
  apply Build.limit
  · let x := atom (.fst (X:=New K n l) (Y:=Target n)) (K:=K)
    let m := x.proj₁.proj₁
    let w := (pair m.proj₂.proj₂.proj₁ (atom .snd).proj₂.proj₁).seq residualCode
    exact pair m.proj₁ (pair x.proj₂.proj₂.proj₁
      (pair w (pair m.proj₂.proj₂.proj₂.proj₁ (atom .snd).proj₂.proj₂)))
  · omega

def recordForCode (P : Policy) :
    Build K (fun z : New K n l × Reply K n => recordFor P z.1 z.2)
      (200+20*P.error+20*P.margin) := by
  apply Build.limit
  · apply Build.seq (q:=lifeCode P.error P.margin) (f:=fun z : New K n l × Reply K n =>
      (z.2,z.1.1.1.2.2.2.1,z.1.1.1.2.2.2.2)); chrom
  · omega

def endFee (P : Policy) (n t : ℕ) := 75000*(n+1)^2 + t + 50*(P.error+P.margin)

def lastCodeD (P : Policy) (T : Glass K n t) :
    Build K (fun z : Pending K n l × Memo n => last P z.1 z.2) (endFee P n t) := by
  apply Build.limit
  · let x := atom (.fst (X:=Pending K n l) (Y:=Memo n)) (K:=K)
    let a := (pair x.proj₁ x.proj₁.proj₂.proj₂).seq (recordForCode P)
    let r := (pair x.proj₁.proj₂.proj₂.proj₂.proj₁ (pair x.proj₂.proj₂.proj₁
      (atom .snd))).seq (combineCode (X:=Colors n))
    exact Build.right ((pair a r).seq (graftCode T))
  · unfold endFee; ring_nf; omega

def joinEnd (P : Policy) (x : Pending K n l) (y : Reply K n) : Ending K n l :=
  .inl (((x.1.1.1.1,y.1,x.1.1.1.2.2),y.2.1),recordFor P x.1 x.1.2.2,recordFor P x.1 y)

def joinCode (P : Policy) : Build K (fun z : Pending K n l × Reply K n =>
    joinEnd P z.1 z.2) (1000+40*(P.error+P.margin)) := by
  apply Build.limit
  · unfold joinEnd
    apply Build.left; apply pair
    · chrom
    · let x := atom (.fst (X:=Pending K n l) (Y:=Reply K n)) (K:=K)
      exact pair ((pair x.proj₁ x.proj₁.proj₂.proj₂).seq (recordForCode P))
        ((pair x.proj₁ (atom .snd)).seq (recordForCode P))
  · omega

def againCode (P : Policy) (t : ℕ) :
    Build K (fun z : Pending K n l × Reply K n => again P z.1 z.2) (endFee P n t) := by
  apply Build.limit
  · let x := atom (.fst (X:=Pending K n l) (Y:=Reply K n)) (K:=K)
    let r := (pair x.proj₁.proj₂.proj₂.proj₂.proj₁ (pair x.proj₂.proj₂.proj₁ (atom .snd))).seq
      (combineCode (X:=Family K n))
    exact (pair x r).seq (joinCode P)
  · unfold endFee; ring_nf; omega

def terminal : Build K (fun z : Pending K n l => z.2.1) 4 := (atom .snd).proj₁

def backupD : Build K (fun x : Round K n l => (x.1.2.2.2.1,x.2,x.2,x.2)) 100 := by
  apply Build.limit; chrom; decide

end WLMI.Flag
end

/-! # The chosen field computation and its branch-sensitive charge -/
noncomputable section
namespace WLMI.Flag
open LV Model
variable {K : Type} [Field K] [DecidableEq K] {n k l J t g r a b c u v d e D : ℕ}
  {P : Policy}

abbrev Finish (K : Type) [Field K] [DecidableEq K] (n l : ℕ) :=
  Jet K (Pending K n l) (Ending K n l)

def finish (T : Glass K n t) (P : Policy) (p : Call K n l) (q : Return K n l) : Finish K n l :=
  Jet.branch terminal
    ((p.input offerToCode).carry.applyB (lastCodeD P T))
    ((q.input offerToCode).carry.applyB (againCode P t))

@[simp] theorem cost_finish (T : Glass K n t) (P : Policy) (p : Call K n l) (q : Return K n l) :
    (finish T P p q).cost = p.cost+q.cost+1 := by simp only [finish,Jet.cost_branch,Jet.cost_applyB,
      Jet.cost_carry,Jet.cost_input]

def finalFee (n t : ℕ) (P : Policy) := 1000*(n+1)+endFee P n t

variable {p : Call K n l} {q : Return K n l} {x : Pending K n l} {i : Colors n}

theorem on_finish (T : Glass K n t)
    (hp : Computes p P (some g) a b) (hc : decided P k J g i x) (he : x.2.1 = true) :
    (finish T P p q).Gives l x b (finalFee n t P + a) (doneStage P i x.1.1) := by
  have hv := hc.valid
  have hx := hp.run _ _ _ _ (offerTo x).2.2.2.1 _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  have hy := (Jet.Gives.input offerToCode (x:=x) hx).carry
  unfold finish
  apply Jet.Gives.loosen (Jet.branch_ok terminal _ _ _ (t:=700*(n+1)+a+3+2+endFee P n t) ?_) _ le_rfl
  · simp only [he,ite_true]
    apply Jet.Gives.applyB (lastCodeD P T) hy
    rintro ⟨z,d⟩ ⟨hz,hd⟩
    change z = x at hz
    subst z
    exact hc.finish he hd
  · unfold finalFee; omega

theorem on_again (T : Glass K n t)
    (hq : Responsive q P g n u r v) (hc : decided P k J g i x) (he : x.2.1 = false) :
    (finish T P p q).Gives l x v (finalFee n t P + u + 2*(supportAt x+1)*r)
      (continues P k J i x.1.1 (supportAt x)) := by
  have hv := hc.valid
  have hx := hq.run _ _ _ _ (offerTo x).2.2.2.1 _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  have hy := (Jet.Gives.input offerToCode (x:=x) hx).carry
  unfold finish
  apply Jet.Gives.loosen (Jet.branch_ok terminal _ _ _
    (t:=700*(n+1)+(u+2*(supportAt x+1)*r)+3+2+endFee P n t) ?_) _ le_rfl
  · simp only [he,Bool.false_eq_true,ite_false]
    apply Jet.Gives.applyB (againCode P t) hy
    rintro ⟨z,d⟩ ⟨hz,hd⟩
    change z = x at hz
    subst z
    exact hc.again he hd
  · unfold finalFee; omega

def proceeds (P : Policy) (k J : ℕ) (i : Colors n) (x : Round K n l) (U a u r : ℕ)
    (y : Ending K n l) (t : ℕ) :=
  (doneStage P i x y ∧ t ≤ U+a) ∨
    ∃ s, continues P k J i x s y ∧ t ≤ U+u+2*(s+1)*r

def closingTime (P : Policy) (n t J D : ℕ) :=
  210+(J+1)*planFee n J D+finalFee n t P

mirror_code WLMI.Flag.undoCode
mirror_code WLMI.Flag.recordForCode
mirror_code WLMI.Flag.terminal
mirror_code WLMI.Flag.joinCode
mirror_code WLMI.Flag.againCode
mirror_code WLMI.Flag.backupD
mirror_code WLMI.Flag.lastCodeD
mirror_code WLMI.Flag.planInput
mirror_code WLMI.Flag.offerToCode
mirror_code WLMI.Flag.finish

def Closing (n l : ℕ) (P : Policy)
    (k J U a u r b c : ℕ) :=
  Realizer (fun p : ∀ o : Twin.World, Jet o.El (New o.El n l) (Ending o.El n l) => coherent% p) fun p => ∀ o, (p o).cost ≤ c ∧
    ∀ i x, prepared P k i x → (p o).Does l x b (proceeds P k J i x.1 U a u r)

def closing_ok (T₀ : ∀ o : Twin.World, Glass o.El n t) (eT : coherent% T₀)
    (F : ∀ o : Twin.World, Families o.El n J) (eF : coherent% F)
    (hg : sizeOK P n J D g)
    (hp : CallBound n l P (some g) a b c) (hq : Adaptive n l P g u r v d) (k : ℕ) :
    Closing n l P k J (closingTime P n t J D) a u r (b+v) (c+d+1) := by
  let packet := hp
  let p₀ := packet.program
  have ep : coherent% p₀ := packet.joint
  have hp₀ := packet.cert
  let packet := hq
  let q₀ := packet.program
  have eq₀ : coherent% q₀ := packet.joint
  have hq₀ := packet.cert
  refine ⟨fun o => (finish (T₀ o) P (p₀ o) (q₀ o)).input (planInput (F o) D k),?_,fun o => ?_⟩
  · together [eT,eF,ep,eq₀]
  obtain ⟨hp,hc⟩ := hp₀ o
  obtain ⟨hq,hd⟩ := hq₀ o
  let T := T₀ o
  let f := F o
  let p := p₀ o
  let q := q₀ o
  refine ⟨?_,?_⟩
  · simp only [Jet.cost_input,cost_finish,p₀,q₀]; omega
  intro i y hy
  let z := (y,plan D f J (k+1) (place y))
  have hz : decided P k J g i z := hy.decide f hg
  cases he : z.2.1 with
  | true =>
    have hm := Jet.Gives.input (planInput f D k) (x:=y) (on_finish (q:=q) T hp hz he)
    apply Jet.Does.loosen (Jet.Does.weaken hm ?_) (by omega)
    rintro w t' ⟨hw,ht⟩
    exact .inl ⟨hw,by unfold closingTime; omega⟩
  | false =>
    have hm := Jet.Gives.input (planInput f D k) (x:=y) (on_again (p:=p) T hq hz he)
    apply Jet.Does.loosen (Jet.Does.weaken hm ?_) (by omega)
    rintro w t' ⟨hw,ht⟩
    exact .inr ⟨supportAt z,hw,by unfold closingTime z; omega⟩

end WLMI.Flag
end

/-! # Paying for a complete call from the initial class potential -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open LV Model
variable {K : Type} [Field K] [DecidableEq K] {n k l J t a b c u r D A U B C : ℕ}
  {P : Policy} {i : Colors n} {x : Round K n l}

def rank (k : ℕ) (x : Round K n l) := potential x.2 / (k+1)
def rounds (n J k : ℕ) := 2*n*J/(k+1)+1
def perRank (t A U u r : ℕ) := 20+t+A+U+u+2*r
def perUnit (J r : ℕ) := 4*Ball.quota J*r

def bank (k J t A U a u r : ℕ) (x : Round K n l) :=
  (rank k x+1)*perRank t A U u r + potential x.2 * perUnit J r + a

theorem rank_drop {x y : Round K n l}
    (h : potential y.2+k+1 ≤ potential x.2) : rank k y < rank k x := by
  have ht : potential y.2+(k+1) ≤ potential x.2 := by omega
  have hh := Nat.div_le_div_right (c:=k+1) ht
  rw [Nat.add_div_right _ (by omega)] at hh
  exact hh

theorem pays_next {x y : Round K n l} {s : ℕ}
    (hd : potential y.2+k+1 ≤ potential x.2)
    (hs : s ≤ 2*Ball.quota J*(potential x.2-potential y.2)) :
    10+A+U+u+2*(s+1)*r + t + bank k J t A U a u r y ≤ bank k J t A U a u r x := by
  have hw := Nat.mul_le_mul_right (perRank t A U u r) (rank_drop hd)
  have hx : potential y.2+(potential x.2-potential y.2) = potential x.2 := by omega
  have hp := congrArg (fun m => m * (4*Ball.quota J*r)) hx
  have hb := Nat.mul_le_mul_right r hs
  change (rank k y+1)*perRank t A U u r ≤ _ at hw
  unfold bank perUnit
  rw [Nat.succ_mul (rank k x)]
  unfold perRank at hw ⊢
  ring_nf at hw hb hp ⊢
  omega

theorem pays_end : 10+A+U+a ≤ bank k J t A U a u r x := by
  unfold bank
  have h := Nat.le_mul_of_pos_left (perRank t A U u r) (Nat.succ_pos (rank k x))
  change _ ≤ (rank k x+1)*perRank t A U u r at h
  unfold perRank at *
  omega

theorem step_pay {w : Ending K n l} {s v : ℕ}
    (hs : s ≤ 1+A+1) (hp : proceeds P k J i x U a u r w v) :
    Jet.pays (Normal P i) (rank k) (bank k J t A U a u r) (Finishes P i) undo t x w
      (4+s+2+1+v) := by
  rcases hp with ⟨⟨d,rfl,hd⟩,ht⟩|⟨q,⟨y,b,rfl,hn,hk,hq,hg⟩,ht⟩
  · exact ⟨hd,le_trans (by omega) pays_end⟩
  · refine ⟨hn,rank_drop hk,?_,fun _ => hg _⟩
    exact le_trans (b:=10+A+U+u+2*(q+1)*r+t+bank k J t A U a u r y)
      (by omega) (pays_next hk hq)

def callTime (n J k t A U a u r : ℕ) :=
  rounds n J k*(perRank t A U u r+20)+2*n*J*perUnit J r+a+100*(n+1)

def callTape (n J k c C : ℕ) := 1+rounds n J k*(c+C+2)

theorem initial_budget (hj : n+n ≤ 2^J) :
    rank k x < rounds n J k ∧
    (50*(n+1)+(bank k J t A U a u r x+20*rounds n J k)+3) ≤ callTime n J k t A U a u r := by
  have hh := potential_le x.2 hj
  have hr : rank k x+1 ≤ rounds n J k := Nat.add_le_add_right (Nat.div_le_div_right hh) _
  have ha := Nat.mul_le_mul_right (perRank t A U u r) hr
  have hu := Nat.mul_le_mul_right (perUnit J r) hh
  refine ⟨hr,?_⟩
  unfold bank callTime
  rw [mul_add (rounds n J k),mul_comm (rounds n J k) 20]; omega

def fromZero : Build K (fun z : Message K n l => (z,(fun _ => (0:ℝ) : Price n))) (50*(n+1)) := by
  open Build in
    apply Build.limit
    · exact pair (atom .copy) (colorTable (f:=fun _ : Message K n l => fun _ : Color (Fin n) => (0:ℝ))
        (atom .zero))
    · ring_nf; omega

mirror_code WLMI.Flag.fromZero

def combine (T₀ : ∀ o : Twin.World, Glass o.El n t) (eT : coherent% T₀) (hj : n+n ≤ 2^J)
    (hop : Opening n l P k A b c) (hcl : Closing n l P k J U a u r B C) :
    CallBound n l P none (callTime n J k (returnFee n t) A U a u r)
      (rounds n J k*(b+B)) (callTape n J k c C) := by
  let packet := hop
  let p₀ := packet.program
  have ep : coherent% p₀ := packet.joint
  have hp₀ := packet.cert
  let packet := hcl
  let q₀ := packet.program
  have eq₀ : coherent% q₀ := packet.joint
  have hq₀ := packet.cert
  refine ⟨fun o => (Jet.many ((p₀ o).carry.link (q₀ o)) (undoCode (T₀ o))
    backupD (rounds n J k)).input fromZero,?_,fun o => ?_⟩
  · together [ep,eq₀,eT]
  obtain ⟨hp,hf⟩ := hp₀ o
  obtain ⟨hq,hg⟩ := hq₀ o
  let T := T₀ o
  let p := p₀ o
  let q := q₀ o
  let op := p.carry.link q
  let y := Jet.many op (undoCode T) backupD (rounds n J k)
  change Computes (y.input fromZero) _ _ _ _ ∧ (y.input fromZero).cost ≤ _
  refine ⟨⟨?_⟩,?_⟩
  · intro z A₀ w i h τ hz ht ha _
    let x : Round o.El n l := ((z,A₀,w,h,τ),fun _ => 0)
    have hi : Normal P i x := ⟨hz,ht,neutral _,ha⟩
    have hd : ∀ x, Normal P i x → op.Does l x (b+B)
        (Jet.pays (Normal P i) (rank k) (bank k J (returnFee n t) A U a u r) (Finishes P i)
          undo (returnFee n t) x) := by
      intro x hx
      apply Jet.Does.link (hf i x hx).carry
      rintro ⟨z,d⟩ s ⟨⟨he,hv⟩,hs⟩
      change z = x at he
      subst z
      apply Jet.Does.weaken (hg i (x,d) ⟨hx,hv⟩)
      intro w v hw
      exact step_pay (by omega) hw
    obtain ⟨hr,hb⟩ := initial_budget (x:=x) (k:=k) (t:=returnFee n t)
      (A:=A) (U:=U) (a:=a) (u:=u) (r:=r) hj
    have hm := Jet.many_ok (undoCode T) backupD hd hi hr
    exact (Jet.Gives.input fromZero (x:=(z,A₀,w,h,τ)) hm).loosen (by omega) le_rfl
  · simp only [Jet.cost_input,y,Jet.cost_many,op,Jet.cost_link,Jet.cost_carry,callTape,p,q,p₀,q₀]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

end WLMI.Flag
end

/-! # Precision at the six levels of the paired problem -/
noncomputable section
namespace WLMI.Flag.Tiers

variable {n J d : ℕ}

def policy (J d : ℕ) : Policy :=
  ⟨(8-d)*(J+4), 10*(J+4), (100-d*10)*(J+4), 110*(J+4)⟩
def q (J d : ℕ) := (policy J d).margin+(J+4)
def stride (J : ℕ) := 112*(J+4)
def digits (J : ℕ) := stride J*(J+2)

theorem multiple (h : n ≤ 2^J) : 8*((n:ℝ)+1) ≤ amp (J+4) := by
  have h1 : 1 ≤ (2:ℝ)^J := amp_one J
  have h2 : (n:ℝ) ≤ 2^J := by exact_mod_cast h
  unfold amp
  rw [pow_add]
  linarith

theorem amp_add (i j : ℕ) : amp (i+j) = amp i * amp j := pow_add _ _ _

theorem enough (h : n ≤ 2^J) (hd : d ≤ 6) : DigitsOK (policy J d) n := by
  have ha := multiple h
  have hb : amp (policy J d).debt + 3*n ≤ amp ((policy J d).debt+(J+4)) := by
    rw [amp_add]
    have hc := mul_le_mul_of_nonneg_left ha (amp_pos (policy J d).debt).le
    have he := mul_le_mul_of_nonneg_right (amp_one (policy J d).debt) (show (0:ℝ) ≤ n by positivity)
    linarith only [hc,he,amp_pos (policy J d).debt]
  have he : (policy J d).debt+(J+4) ≤ (policy J d).error := by
    change (8-d)*(J+4)+_ ≤ 10*(J+4)
    rw [← Nat.succ_mul]; gcongr; omega
  refine ⟨hb.trans (amp_mono he),hb.trans (amp_mono (he.trans ?_)),?_⟩
  · unfold policy; dsimp; gcongr; omega
  · apply le_trans (b:=amp ((J+4)+(policy J d).margin))
    · rw [amp_add]; exact mul_le_mul_of_nonneg_right (by linarith) (amp_pos _).le
    · apply amp_mono
      change _ + (100-d*10)*(J+4) ≤ 110*(J+4)
      rw [add_comm,← Nat.succ_mul]; gcongr; omega

theorem fits (h : n ≤ 2^J) {e : ℕ} (hd : d ≤ 6) (he : e < d) :
    FitsPolicy (policy J d) (policy J e) n (q J d) := by
  have ha := multiple h
  have hn : (0:ℝ) ≤ n := by positivity
  constructor
  · apply le_trans (b:=amp ((policy J d).debt+(J+4)))
    · rw [amp_add]
      have h1 := mul_le_mul_of_nonneg_left ha (amp_pos (policy J d).debt).le
      have h2 := mul_le_mul_of_nonneg_right (amp_one (policy J d).debt) hn
      linarith only [h1,h2,amp_pos (policy J d).debt]
    · apply amp_mono
      change (8-d)*(J+4)+_ ≤ (8-e)*(J+4)
      rw [← Nat.succ_mul]; gcongr; omega
  · exact le_rfl
  · apply le_trans (b:=amp (q J d+(J+4)))
    · rw [amp_add]; exact mul_le_mul_of_nonneg_left (by linarith) (amp_pos _).le
    · apply amp_mono
      change (100-d*10)*(J+4)+(J+4)+(J+4) ≤ (100-e*10)*(J+4)
      rw [← Nat.succ_mul,← Nat.succ_mul]; gcongr; omega
  · unfold q; rw [amp_add]
    have h1 : amp (policy J e).error ≤ amp (policy J d).margin := by
      apply amp_mono
      change 10*(J+4) ≤ (100-d*10)*(J+4)
      gcongr; omega
    have h2 := amp_one (policy J d).margin
    have h3 := mul_le_mul_of_nonneg_left ha (amp_pos (policy J d).margin).le
    linarith only [hn,h1,h2,h3,mul_le_mul_of_nonneg_left h1 hn,mul_le_mul_of_nonneg_left h2 hn]

theorem size (h : n ≤ 2^J) (hj : 0 < J) :
    sizeOK (policy J d) n J (stride J) (digits J) := by
  have hf : Ball.factor (n+n)*amp (policy J d).span ≤ amp (stride J) := by
    apply le_trans (b:=amp ((J+4)+(policy J d).span))
    · rw [amp_add]
      apply mul_le_mul_of_nonneg_right _ (amp_pos _).le
      unfold Ball.factor
      push_cast
      linarith [multiple h]
    · apply amp_mono
      change _ + 110*(J+4) ≤ 112*(J+4)
      omega
  refine ⟨⟨(amp_pos _).le,hf,hj⟩,h,?_⟩
  rw [digits,show stride J*(J+2)=stride J+stride J*(J+1) by ring,amp_add]
  apply mul_le_mul_of_nonneg_right _ (amp_pos _).le
  refine le_trans ?_ hf
  apply mul_le_mul_of_nonneg_right _ (amp_pos _).le
  unfold Ball.factor
  push_cast
  linarith

end WLMI.Flag.Tiers
end

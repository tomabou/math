import WLMI.Scaling.WarmPass

/-! # Scaling on the paired instance. No full dictionary is passed between digits. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Skin WLMI.Flag Model Model.Build Layer LV
variable {K : Type} [Field K] [DecidableEq K] {n r k h l t a b N j : ℕ}
  {A : Pack K n r} {u z w : Wt (n+n)} {y : Wt n} {s : Finset (Fin (n+n))} {ρ : ℝ}
  (Q : Select K n r t) (T : Skin.Kit K n r a) (B : MM.Product K n n r b)
  (G : Three.Gear n N h k) (J : Spine.Kit K n h) (M : Spine.Motor K n r h l)

abbrev Seed (K : Type) (n r : ℕ) := Pack K n r × ℝ × Wt (n+n)
abbrev Query (K : Type) (n r : ℕ) := Pack K n r × ℝ × Wt n × Prices (n+n)
abbrev State (K : Type) (n r : ℕ) := Query K n r × Portal.Header n

def initialCode :
    Build K (fun x : Seed K n r => (x.1,x.2.1,(0:Wt n),(0:Wt (n+n)),x.2.2)) (50+n*30) := by
  apply Build.limit
  · apply Build.pair
    · scalar
    · apply Build.pair
      · scalar
      · apply Build.pair
        · exact Build.table (atom .zero)
        · exact Build.pair (Build.table (atom .zero)) (atom .snd).proj₂
  · ring_nf; omega

def furtherCode (hn : 0 < n) : Build K (fun x : State K n r =>
    (x.1.1,x.1.2.1,headerPrice K hn x.2,newWeights x.1.2.1 x.1.2.2.2))
    (4000*(n+1)*(Ordering.levels n+1)) := by
  apply Build.limit
  · exact Build.pair (atom .fst).proj₁ (Build.pair (atom .fst).proj₂.proj₁ (Build.pair
      ((atom .snd).seq (priceCode hn)) ((Build.pair (atom .fst).proj₂.proj₁
        (atom .fst).proj₂.proj₂.proj₂).seq weightsCode)))
  · ring_nf; omega

def queryCode :
    Build K (fun x : Query K n r => (x.1,x.2.2.1,x.2.2.2.1)) 40 := by
  apply Build.limit; scalar; decide

structure Engine (K : Type) [Field K] [DecidableEq K] (n r l fee err : ℕ) where
  pos : 0 < n
  jet : Jet K (Input K n r) (Portal.Header n)
  ok : ∀ {A : Pack K n r} {u z : Wt (n+n)} {y : Wt n} {s : Finset (Fin (n+n))},
    Mild A u y s → Next u z →
    ∃ v : Config K n (n+n), Ordered (front (view A)) (partition K n) z v ∧
      defect v.tab = 0 ∧ jet.Gives l (A,y,z) err fee (fun x => x = Portal.head v)

def near : Engine K n r l (time M t a b k) (Spine.danger n N) :=
  ⟨J.pos,pass Q T B G J M,fun hs hz => pass_ok Q T B G J M hs hz⟩

def charges (t a b k : ℕ) := 5000*(n+1)*(Ordering.levels n+1)+time M t a b k

variable {fee err : ℕ} (E : Engine K n r l fee err)

def oneDigit : Jet K (Query K n r) (State K n r) :=
  ((E.jet).input queryCode).carry

def digits : ℕ → Jet K (Seed K n r) (State K n r)
  | 0 => (oneDigit E).input initialCode
  | j+1 => (digits j).link ((oneDigit E).input (furtherCode E.pos))

def digitCost (n fee : ℕ) := 5000*(n+1)*(Ordering.levels n+1)+fee

def Result (A : Pack K n r) (ρ : ℝ) (w : Wt (n+n)) (j : ℕ) (x : State K n r) : Prop :=
  ∃ v : Config K n (n+n), StageOK (front (view A)) (partition K n) w ρ j (ρ,x.1.2.2.2,v) ∧
    x.1.1 = A ∧ x.1.2.1 = ρ ∧ x.2 = Portal.head v

theorem one_ok {c : Prices (n+n)} (hs : Mild A u y s)
    (hz : Next u c.1) (hc : Rounded ρ w j c) :
    (oneDigit E).Gives l (A,ρ,y,c) (err) (fee+45)
      (Result A ρ w j) := by
  obtain ⟨v,ho,hf,hg⟩ := E.ok hs hz
  apply (Jet.Gives.input queryCode (x:=(A,ρ,y,c)) hg).carry.weaken _ (by omega) le_rfl
  rintro ⟨x,z⟩ ⟨hx,he⟩
  dsimp only at hx he
  subst x z
  exact ⟨v,⟨rfl,hc,ho,hf⟩,rfl,rfl,rfl⟩

theorem digits_ok (hs : Basis (front (view A)) (partition K n) s)
    (hw : Within ρ w) (j : ℕ) :
    (digits E j).Gives l (A,ρ,w) ((j+1)*err)
      ((j+1)*digitCost n fee) (Result A ρ w j) := by
  induction j with
  | zero =>
    have hz : Next (0:Wt (n+n)) 0 := ⟨fun _ => whole_zero,by simp,by simp⟩
    have hc := startWeights hw
    have hg := one_ok E (Mild.start hs) hz hc
    rw [digits]
    exact (Jet.Gives.input initialCode (x:=(A,ρ,w)) hg).loosen
      (by unfold digitCost; ring_nf; omega) (by simp)
  | succ j ih =>
    rw [digits,add_mul (j+1) 1,one_mul]
    have hg : ∀ x, Result A ρ w j x →
        ((oneDigit E).input (furtherCode E.pos)).Gives l x (err)
        (4000*(n+1)*(Ordering.levels n+1)+(fee+45)+3) (Result A ρ w (j+1)) := by
      rintro x ⟨v,ho,h₁,h₂,h₃⟩
      apply Jet.Gives.input
      rw [h₁,h₂,h₃,header_ok ho.ordered ho.full E.pos]
      exact one_ok E (mild_again ho.ordered ho.full) ho.coeff.next ho.coeff.more
    exact (ih.link hg).loosen (by unfold digitCost; ring_nf; omega) le_rfl

theorem digits_tape (j : ℕ) :
    (digits E j).cost ≤ (j+1)*(E.jet.cost+1) := by
  induction j with
  | zero => simp only [digits,Jet.cost_input,oneDigit,Jet.cost_carry]; simp
  | succ j ih =>
    simp only [digits,Jet.cost_link,Jet.cost_input,oneDigit,Jet.cost_carry]
    rw [Nat.succ_mul]
    omega

end WLMI.Copanel
end

/-! # From a thin initial dictionary to a certified price split -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Skin WLMI.Flag Model Model.Build Layer LV
variable {K : Type} [Field K] [DecidableEq K] {n r k h l t a b N j : ℕ}
  {A : Pack K n r} {u z w : Wt (n+n)} {y : Wt n} {s : Finset (Fin (n+n))} {ρ : ℝ}
  (Q : Select K n r t) (T : Skin.Kit K n r a) (B : MM.Product K n n r b)
  (G : Three.Gear n N h k) (J : Spine.Kit K n h) (M : Spine.Motor K n r h l)

def readout (v : Wt n) (ρ : ℝ) (x : Portal.Header n) :=
  (decode x.labs.2, prices v (fun i => ρ*x.y i) x.labs.2)

def outputCode : Build K (fun z : Wt n × ℝ × Portal.Header n => readout z.1 z.2.1 z.2.2)
    (7000*(n+1)^2) := by
  apply Build.limit
  · unfold readout
    exact Build.pair ((atom .snd).proj₂.proj₁.proj₂.seq decodeCode)
      ((Build.pair (atom .fst) (Build.pair (Build.table (rt (atom .fst).proj₂.proj₁
        (Build.read (atom .fst).proj₂.proj₂.proj₂.proj₁.proj₂ (atom .snd))))
        (atom .snd).proj₂.proj₁.proj₂)).seq Flag.priceCode)
  · ring_nf; omega

def give (q : ℕ) (x : Skin.Message K n r l) (z : State K n r) :=
  let d := readout x.2.2.1 x.2.2.2.2 z.2
  note d.1 d.2 (2^q*x.2.2.2.2)

def giveCode (q : ℕ) :
    Build K (fun z : Skin.Message K n r l × State K n r => give q z.1 z.2)
      (50000*(n+1)^2+20*q) := by
  apply Build.limit
  · exact (Build.pair ((Build.pair (atom .fst).proj₂.proj₂.proj₁
      (Build.pair (atom .fst).proj₂.proj₂.proj₂.proj₂ (atom .snd).proj₂)).seq outputCode)
      (rt (powerOfTwo q) (atom .fst).proj₂.proj₂.proj₂.proj₂)).seq noteCode
  · ring_nf; omega

def feedCode (j : ℕ) : Build K (fun x : Skin.Message K n r l =>
    (x.2.1,(2:ℝ)^j*x.2.2.2.2,colored x.2.2.1)) (1000*(n+1)+20*j) := by
  apply Build.limit
  · exact Build.pair (atom .snd).proj₁ (Build.pair
      (rt (powerOfTwo j) (atom .snd).proj₂.proj₂.proj₂)
      ((atom .snd).proj₂.proj₁.seq coloredCode))
  · omega

variable {fee err p j' : ℕ} (E : Engine K n r l fee err)
  (D : Build K (fun z : Skin.Message K n r l × State K n r => give j' z.1 z.2) p)

def publish (j : ℕ) : Skin.Call K n r l :=
  (((digits E j).input (feedCode j)).carry).applyB D

def publishCost (n fee p j : ℕ) := (j+1)*digitCost n fee+1100*(n+1)+20*j+p

theorem publish_tape (j : ℕ) :
    (publish E D j).cost ≤ (j+1)*(E.jet.cost+1) :=
  digits_tape E j

variable {v : Wt n} {s₀ : Alphabet K l}  {c d : Colors n} {H : ℝ}

theorem publish_ok (hw : Within (2^j*ρ) v) (ha : Aim (law (view A)) v c H) (hr : 0 ≤ ρ)
    (hh : 0 ≤ H) (hs : H+3*n*ρ ≤ 2^j'*ρ) :
    (publish E D j).Gives l (s₀,A,v,d,ρ) ((j+1)*err)
      (publishCost n fee p j) (fun z =>
        Success (law (view A)) v c d z ((2*n:ℝ)*(2^j'*ρ)) (H+3*n*ρ) (2^j'*ρ)) := by
  have hg := digits_ok E (basis_of_law ha.live) (within_colored hw hr) j
  have hf := (Jet.Gives.input (feedCode j) (x:=(s₀,A,v,d,ρ)) hg).carry
  apply Jet.Gives.loosen (Jet.Gives.applyB D hf ?_) _ le_rfl
  · rintro ⟨x,z⟩ ⟨hx,y,hy,_,_,hz⟩
    change x = (s₀,A,v,d,ρ) at hx
    change z.2 = Portal.head y at hz
    subst x
    have hc := (response hy hr).success (h:=d) ha (represented _) hh (by positivity) hs
    simp only [give,hz]
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Color,Nat.cast_mul,
      Nat.cast_ofNat,mul_comm (n:ℝ) 2] using! hc
  · unfold publishCost; ring_nf; omega

def call (j q : ℕ) : Skin.Call K n r l :=
  publish (near Q T B G J M) (giveCode q) j

def work (t a b k j q : ℕ) := (j+1)*charges M t a b k+52000*(n+1)^2+20*j+20*q

theorem call_tape (j q : ℕ) :
    (call Q T B G J M j q).cost ≤ (j+1)*((Spine.digit G J M).cost+1) :=
  publish_tape (near Q T B G J M) (giveCode q) j

variable {q : ℕ}

theorem call_ok (hw : Within (2^j*ρ) v) (ha : Aim (law (view A)) v c H) (hr : 0 ≤ ρ)
    (hh : 0 ≤ H) (hs : H+3*n*ρ ≤ 2^q*ρ) :
    (call Q T B G J M j q).Gives l (s₀,A,v,d,ρ) ((j+1)*Spine.danger n N)
      (work M t a b k j q) (fun z =>
        Success (law (view A)) v c d z ((2*n:ℝ)*(2^q*ρ)) (H+3*n*ρ) (2^q*ρ)) := by
  exact (publish_ok (near Q T B G J M) (giveCode q) hw ha hr hh hs).loosen
    (by unfold work publishCost charges digitCost; ring_nf; omega) le_rfl

end WLMI.Copanel
end

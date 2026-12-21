import WLMI.Blocking.RoundsCost

/-! # From the thin initial representation to one new digit -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Model Model.Build LV Layer WLMI.Flag Skin
open Copanel (Select Mild)
variable {K : Type} [Field K] [DecidableEq K] {n r d k h l a b t N j χ u fee err : ℕ}
  {A : Pack K n r} {v z w : Wt (n+n)} {y : Wt n} {s : Finset (Fin (n+n))}
  {α : Weave.Good K l} {ρ : ℝ}
  (Q : Select K n r t) (T : Skin.Kit K n r a)
  (W : Menu.Supply n d k h l χ) (G : Three.Gear n N h j)

abbrev Request (K : Type) (n r l : ℕ) := Alphabet K l × Copanel.Input K n r
abbrev Seed (K : Type) (n r : ℕ) :=
  Wt (n+n) × Portal.Header n × Half.Part K n (n+n) (r+r)

def reserved (d : ℕ) (x : Seed K n r) : Panel.Base K n d :=
  (x.2.1.1.1,fun i => Panel.embed d 0 (x.2.2.1 i),fun e => Panel.embed d 0 (x.2.2.2 e))

def plant (d : ℕ) (x : Alphabet K l × Seed K n r) : Rounds.Data K n d l :=
  (x.1,x.2.1,x.2.2.1,reserved d x.2,r+r)

def plantFee (n d : ℕ) := 1000*(n+1)*(d+1)
def plantCode (d : ℕ) : Build K (plant (K:=K) (n:=n) (r:=r) (l:=l) d) (plantFee n d) := by
  apply Build.limit
  · unfold plant reserved
    apply Build.pair (atom .fst)
    apply Build.pair (atom .snd).proj₁
    apply Build.pair (atom .snd).proj₂.proj₁
    apply Build.pair
    · apply Build.pair
      · scalar
      · apply Build.pair
        · apply Build.table
          exact (Build.pair (atom .nzero)
            (Build.read (atom .fst).proj₂.proj₂.proj₂.proj₁ (atom .snd))).seq Panel.embedCode
        · apply Build.table
          exact (Build.pair (atom .nzero)
            (Build.read (atom .fst).proj₂.proj₂.proj₂.proj₂ (atom .snd))).seq Panel.embedCode
    · exact natural _
  · unfold plantFee; ring_nf; omega

def primer (d : ℕ) (x : Copanel.Input K n r) :=
  reserved d (x.2.2,Portal.head (Copanel.setUp Q T x),origin Q T x)

theorem primer_ok (x : Copanel.Input K n r) (hp : (Copanel.setUp Q T x).tab.2.1 = partition K n)
    (hd : r+r ≤ d) : Rounds.Ready (Copanel.setUp Q T x) (primer Q T d x) (r+r) := by
  refine ⟨hp,⟨?_,fun he => he⟩,?_,?_⟩
  · intro i e
    rw [origin_ok Q T x i e]
    exact congrArg (_ + ·) (Panel.embed_dot (d:=d) (s:=0) (A:=(origin Q T x).1 i)
      (C:=(origin Q T x).2 e) (by omega)).symm
  · intro i
    exact (show 0+(r+r) = r+r by omega) ▸ Panel.embed_quiet (d:=d) (s:=0) (A:=(origin Q T x).1 i)
  · intro e
    exact (show 0+(r+r) = r+r by omega) ▸ Panel.embed_quiet (d:=d) (s:=0) (A:=(origin Q T x).2 e)

def enter (d : ℕ) : Build K (fun x : Request K n r l =>
    Rounds.store x.1 x.2.2.2 (Copanel.setUp Q T x.2) (primer Q T d x.2) (r+r))
    (20+initialCost n r t a+plantFee n d) := by
  apply Build.limit
  · exact (Build.pair (atom .fst) ((atom .snd).seq (initialCode Q T))).seq (plantCode d)
  · omega

def exitCode : Build K (fun x : Rounds.Data K n d l => x.2.2.1) 10 :=
  (atom .snd).proj₂.proj₁.limit (by decide)

def digit : Jet K (Request K n r l) (Portal.Header n) :=
  ((Rounds.iterate (K:=K) W G (Rounds.moves k)).input (enter Q T d)).applyB exitCode

def digitFee (n r d k h l j χ t a : ℕ) :=
  100+initialCost n r t a+plantFee n d+Rounds.factor h l j χ*n*k^3

theorem digit_ok (hp : 0 < r) (hr : r ≤ k^2) (α : Weave.Good K l)
    (hs : Mild A v y s) (hz : Next v z) :
    ∃ V : Config K n (n+n), Ordered (front (view A)) (partition K n) z V ∧ defect V.tab = 0 ∧
    (digit Q T W G).Gives l (α.val,A,y,z) (Rounds.error n k N h)
      (digitFee n r d k h l j χ t a) (fun x => x = Portal.head V) := by
  let x : Copanel.Input K n r := (A,y,z)
  let H := Fast.heap K Q.pos
  obtain ⟨hg,hb,hf⟩ := Copanel.setUp_ok Q T hs hz
  obtain ⟨ho,he,_⟩ := Layer.digit H hg
  have hd : r+r ≤ d := by have := W.hw; ring_nf at this; omega
  have hw := Rounds.digit_ok W G H α (primer_ok Q T x hb hd) hg hp hr hf (by omega)
  refine ⟨_,ho,he,?_⟩
  have hi := Jet.Gives.input (x:=(α.val,x)) (enter Q T d) hw
  apply (Jet.Gives.applyB exitCode hi (Q:=fun x => x = Portal.head _) (fun _ hx => hx)).loosen _ le_rfl
  have h := Rounds.time_le (j:=j) (l:=l) (χ:=χ) W.toSizes
  unfold digitFee
  omega

end WLMI.Far
end

/-! # Scaling while retaining the actual distinct field elements in the input -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Model Model.Build LV Layer WLMI.Flag Skin
open Copanel (Select Mild)
variable {K : Type} [Field K] [DecidableEq K] {n r d k h l a b t N j χ u fee err : ℕ}
  {A : Pack K n r} {v z w : Wt (n+n)} {y : Wt n} {s : Finset (Fin (n+n))}
  {α : Weave.Good K l} {ρ : ℝ}
  (Q : Select K n r t) (T : Skin.Kit K n r a)
  (W : Menu.Supply n d k h l χ) (G : Three.Gear n N h j)

structure Refiner (K : Type) [Field K] [DecidableEq K] (n r l fee err : ℕ) where
  pos : 0 < n
  jet : Jet K (Request K n r l) (Portal.Header n)
  ok : ∀ {A : Pack K n r} {v z : Wt (n+n)} {y : Wt n} {s : Finset (Fin (n+n))}
      (α : Weave.Good K l),
    Mild A v y s → Next v z →
    ∃ V : Config K n (n+n), Ordered (front (view A)) (partition K n) z V ∧
      defect V.tab = 0 ∧ jet.Gives l (α.val,A,y,z) err fee (fun x => x = Portal.head V)

def refiner (hp : 0 < r) (hr : r ≤ k^2) :
    Refiner K n r l (digitFee n r d k h l j χ t a) (Rounds.error n k N h) :=
  ⟨Q.pos,digit Q T W G,fun α hs hz => digit_ok Q T W G hp hr α hs hz⟩

abbrev Ask (K : Type) (n r l : ℕ) := Alphabet K l × Copanel.Query K n r
abbrev Answer (K : Type) (n r l : ℕ) := Alphabet K l × Copanel.State K n r
abbrev Start (K : Type) (n r l : ℕ) := Alphabet K l × Copanel.Seed K n r

def keep {X Y : Type} {f : X → Y} (p : Build K f a) :
    Build K (fun z : Alphabet K l × X => (z.1,f z.2)) (a+5) :=
  (Build.pair (atom .fst) ((atom .snd).seq p)).limit (by omega)
def distribute : Build K (fun x : Ask K n r l × Portal.Header n =>
    ((x.1.1,x.1.2,x.2) : Answer K n r l)) 40 := by
  apply Build.limit; scalar; decide

variable (E : Refiner K n r l fee err)
def one : Jet K (Ask K n r l) (Answer K n r l) :=
  ((E.jet.input (keep Copanel.queryCode)).carry).applyB distribute

def digits : ℕ → Jet K (Start K n r l) (Answer K n r l)
  | 0 => (one E).input (keep Copanel.initialCode)
  | i+1 => (digits i).link ((one E).input (keep (Copanel.furtherCode E.pos)))

def output (s₀ : Alphabet K l) (A : Pack K n r) (ρ : ℝ) (w : Wt (n+n)) (i : ℕ)
    (x : Answer K n r l) := x.1 = s₀ ∧ Copanel.Result A ρ w i x.2

theorem one_ok {c : Prices (n+n)} (α : Weave.Good K l) (hs : Mild A v y s)
    (hz : Next v c.1) (hc : Rounded ρ w j c) :
    (one E).Gives l (α.val,A,ρ,y,c) err (fee+90) (output α.val A ρ w j) := by
  obtain ⟨V,ho,hf,hg⟩ := E.ok α hs hz
  have hi := Jet.Gives.input (keep Copanel.queryCode) (x:=(α.val,A,ρ,y,c)) hg
  apply Jet.Gives.loosen (Jet.Gives.applyB distribute hi.carry ?_) (by omega) le_rfl
  rintro ⟨x,z⟩ ⟨hx,he⟩
  dsimp only at hx he
  subst x z
  exact ⟨rfl,V,⟨rfl,hc,ho,hf⟩,rfl,rfl,rfl⟩

theorem digits_ok (α : Weave.Good K l) (hs : Basis (front (view A)) (partition K n) s)
    (hw : Within ρ w) (j : ℕ) :
    (digits E j).Gives l (α.val,A,ρ,w) ((j+1)*err)
      ((j+1)*Copanel.digitCost n fee) (output α.val A ρ w j) := by
  induction j with
  | zero =>
    have hz : Next (0:Wt (n+n)) 0 := ⟨fun _ => whole_zero,by simp,by simp⟩
    have hg := one_ok E α (Mild.start hs) hz (startWeights hw)
    rw [digits]
    exact (Jet.Gives.input (keep Copanel.initialCode) (x:=(α.val,A,ρ,w)) hg).loosen
      (by unfold Copanel.digitCost; ring_nf; omega) (by simp)
  | succ j ih =>
    rw [digits,add_mul (j+1) 1,one_mul]
    have hg : ∀ x, output α.val A ρ w j x →
        ((one E).input (keep (Copanel.furtherCode E.pos))).Gives l x err
        (4000*(n+1)*(Ordering.levels n+1)+5+(fee+90)+3) (output α.val A ρ w (j+1)) := by
      rintro x ⟨h₀,V,ho,h₁,h₂,h₃⟩
      apply Jet.Gives.input
      rw [h₀,h₁,h₂,h₃,Copanel.header_ok ho.ordered ho.full E.pos]
      exact one_ok E α (Copanel.mild_again ho.ordered ho.full) ho.coeff.next ho.coeff.more
    exact (ih.link hg).loosen (by unfold Copanel.digitCost; ring_nf; omega) le_rfl

theorem digits_tape (j : ℕ) :
    (digits E j).cost ≤ (j+1)*(E.jet.cost+1) := by
  induction j with
  | zero => simp [digits,one]
  | succ j ih =>
    simp only [digits,Jet.cost_link,Jet.cost_input,one,Jet.cost_carry,Jet.cost_applyB]
    rw [Nat.succ_mul]
    omega

end WLMI.Far
end

/-! # A costed rounded call in the large-ground-set regime -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Model Model.Build LV Layer WLMI.Flag Skin
open Copanel (Select Mild)
variable {K : Type} [Field K] [DecidableEq K] {n r d k h l a b t N j χ u fee err : ℕ}
  {A : Pack K n r} {v z w : Wt (n+n)} {y : Wt n} {s : Finset (Fin (n+n))}
  {α : Weave.Good K l} {ρ : ℝ}
  (Q : Select K n r t) (T : Skin.Kit K n r a)
  (W : Menu.Supply n d k h l χ) (G : Three.Gear n N h j)

variable (E : Refiner K n r l fee err)
  {x : Wt n} {c m : Colors n} {H : ℝ} {q : ℕ}

def feedCode (j : ℕ) : Build K (fun x : Skin.Message K n r l =>
    ((x.1,x.2.1,(2:ℝ)^j*x.2.2.2.2,colored x.2.2.1) : Start K n r l))
    (1100*(n+1)+20*j) :=
  (Build.pair (atom .fst) (Copanel.feedCode j)).limit (by omega)

def payout (hn : 0 < n) (q : ℕ) :
    Build K (fun z : Skin.Message K n r l × Answer K n r l =>
      Copanel.give q z.1 z.2.2) (66000*(n+1)*(Ordering.levels (n+n)+1)+20*q) := by
  apply Build.limit
  · exact (Build.pair (atom .fst) (atom .snd).proj₂).seq (giveCode hn q)
  · ring_nf; omega

def publish (j q : ℕ) : Skin.Call K n r l :=
  (((digits E j).input (feedCode j)).carry).applyB (payout E.pos q)

def publishFee (n fee j q : ℕ) :=
  (j+1)*Copanel.digitCost n fee+68000*(n+1)*(Ordering.levels (n+n)+1)+20*j+20*q

theorem publish_ok (α : Weave.Good K l) (hw : Within (2^j*ρ) x)
    (ha : Aim (law (view A)) x c H) (hr : 0 ≤ ρ) (hh : 0 ≤ H)
    (hs : H+3*n*ρ ≤ 2^q*ρ) :
    (publish E j q).Gives l (α.val,A,x,m,ρ) ((j+1)*err)
      (publishFee n fee j q) (fun z =>
        Success (law (view A)) x c m z ((2*n:ℝ)*(2^q*ρ)) (H+3*n*ρ) (2^q*ρ)) := by
  have hg := digits_ok E α (basis_of_law ha.live) (within_colored hw hr) j
  have hf := (Jet.Gives.input (feedCode j) (x:=(α.val,A,x,m,ρ)) hg).carry
  apply Jet.Gives.loosen (Jet.Gives.applyB (payout E.pos q) hf ?_) _ le_rfl
  · rintro ⟨v,z⟩ ⟨hv,_,y,hy,_,_,hz⟩
    change v = (α.val,A,x,m,ρ) at hv
    change z.2.2 = Portal.head y at hz
    subst v
    have hc := (response hy hr).success (h:=m) ha (represented _) hh (by positivity) hs
    simp only [Copanel.give,hz]
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Color,Nat.cast_mul,
      Nat.cast_ofNat,mul_comm (n:ℝ) 2] using! hc
  · unfold publishFee; ring_nf; omega

theorem bounded {P : Policy} (ho : DigitsOK P n) (j : ℕ) :
    Skin.Split.Computes (publish E j P.margin) P (Option.some j) (publishFee n fee j P.margin)
      ((j+1)*err) := by
  constructor
  intro z A w a m τ hz ht ha hw
  have hh : 0 ≤ amp P.debt*τ := mul_nonneg (amp_pos _).le ht
  have hs : amp P.debt*τ+3*n*τ ≤ amp P.margin*τ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right ho.gap ht
  apply (publish_ok (m:=m) E (j:=j) (q:=P.margin) ⟨z,hz⟩ hw ha ht hh hs).weaken
    _ le_rfl le_rfl
  intro d hd
  apply hd.weaken
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ho.span ht
  · rw [← add_mul]; exact mul_le_mul_of_nonneg_right ho.error ht
  · exact le_rfl

end WLMI.Far
end

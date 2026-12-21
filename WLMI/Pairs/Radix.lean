import WLMI.Pairs.BridgeCost
import WLMI.Random.JetFold
import WLMI.Delay.RapidScale
import WLMI.Language.Clock
import WLMI.Delay.RapidParameter

/-! # A numerical split from signed leading digits, with its running time -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Model Model.Build LV Layer Rapid
variable {K : Type} [Field K] [DecidableEq K] {n m k l q : ℕ}

abbrev Ask (K : Type) (n : ℕ) := Family K n × Wt n × Colors n × ℝ

def digitInput (k : ℕ) : Build K (fun z : Ask K n =>
    send k (z.1,z.2.1,z.2.2.2)) (3100*(n+1)^2+20*k) := by
  apply Build.limit
  · apply Build.seq (q:=sendCode k) (f:=fun z : Ask K n => (z.1,z.2.1,z.2.2.2)); chrom
  · ring_nf; omega

abbrev Symbol (n : ℕ) := Colors n × Price n

def noteCode : Build K (fun z : Symbol n × ℝ => note z.1.1 z.1.2 z.2)
    (41000*(n+1)^2) := by
  apply Build.limit
  · unfold note
    apply Build.share (f:=fun z : Symbol n × ℝ => (height z.1.2 z.2, base z.1.2 z.2))
      (g:=fun z t => (z.1.1,t.1,t.2,z.1.2))
    · exact (pair (atom .fst).proj₂ (atom .snd)).seq groupCode
    · chrom
  · ring_nf; omega

def publish (q : ℕ) (x : Ask K n) (y : Stage K n (n+n)) :=
  let z := finalPair x.2.1 x.2.2.2 y
  note z.1 z.2 (2^q*x.2.2.2)

def publishCode (q : ℕ) :
    Build K (fun z : Ask K n × Stage K n (n+n) => publish q z.1 z.2)
      (50000*(n+1)^2+20*q) := by
  apply Build.limit
  · exact (pair ((pair (atom .fst).proj₂.proj₁
      (pair (atom .fst).proj₂.proj₂.proj₂ (atom .snd))).seq finalCode)
        (rt (powerOfTwo q) (atom .fst).proj₂.proj₂.proj₂)).seq noteCode
  · ring_nf; omega

variable (M : MM.Shapes) (P : MM.Square) (hn : 0 < n)

def leadingJet (k l : ℕ) : Jet K (Signed K n (n+n)) (Stage K n (n+n)) :=
  ⟨_,bits (Rapid.length (n+n)) l,
    allDigits (device hn (Nat.le_add_right n n) l) M (method P hn (Nat.le_add_right n n)) k⟩

def digitSplit (k l q : ℕ) : Jet K (Ask K n) (Memo n) :=
  (((leadingJet M P hn k l).input (digitInput k)).carry).applyB (publishCode q)

theorem digit_tape (k l q : ℕ) :
    (digitSplit (K:=K) M P hn k l q).cost ≤ 40*(n+n)*(bins (n+n)+1)*(l+1) :=
  paid_tape l (by omega)

def costDigits (n k l q : ℕ) := 54000*(n+1)^2+20*k+20*q+
  (k+1)*(unitCost M (n+n) n (normalization P (n+n) n) (depth (n+n)) l (bins (n+n))+2)

def riskDigits (n k : ℕ) := (k+1)*digitRisk (n+n) n (Rapid.length (n+n))

variable {A : Family K n} {w : Wt n} {a h : Colors n} {ρ H : ℝ}

theorem digitSplit_ok (hw : Within (2^k*ρ) w) (ha : Aim (law A) w a H) (hr : 0 ≤ ρ)
    (hh : 0 ≤ H) (hs : H+3*n*ρ ≤ 2^q*ρ) :
    (digitSplit M P hn k l q).Gives l (A,w,h,ρ) (riskDigits n k) (costDigits M P n k l q)
      (fun d => Success (law A) w a h d ((2*n:ℝ)*(2^q*ρ)) (H+3*n*ρ) (2^q*ρ)) := by
  obtain ⟨y,hy,he⟩ := all_ok (device hn (Nat.le_add_right n n) l) M
    (method P hn (Nat.le_add_right n n)) (basis_of_law ha.live) (within_colored hw hr) k
  have hh' : (leadingJet M P hn k l).Gives l (send k (A,w,ρ)) (riskDigits n k)
      ((k+1)*(unitCost M (n+n) n (normalization P (n+n) n) (depth (n+n)) l (bins (n+n))+2))
      (fun z => z = y) := he
  have hf := (Jet.Gives.input (digitInput k) (x:=(A,w,h,ρ)) hh').carry
  apply Jet.Gives.loosen (Jet.Gives.applyB (publishCode q) hf ?_) _ le_rfl
  · rintro ⟨x,z⟩ ⟨hx,hz⟩
    dsimp only at hx hz
    subst x z
    have hc := (response hy hr).success (h:=h) ha (represented _) hh (by positivity) hs
    simpa only [publish,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Color,
      Nat.cast_mul,Nat.cast_ofNat,mul_comm (n:ℝ) 2] using hc
  · unfold costDigits; ring_nf; omega

theorem Success.weaken {P : Rule (Fin n)} {z : Memo n} {L L' E E' B B' : ℝ}
    (hz : Success P w a h z L E B) (hl : L ≤ L') (he : E ≤ E') (hb : B' ≤ B) :
    Success P w a h z L' E' B' :=
  ⟨hz.valid.weaken hl he hb,hz.selected,hz.units⟩

end WLMI.Flag
end

/-!
# Distinct specializations from independent binary words

The alphabet is an explicit input. One sample is obtained by a scan,
adding only the coefficients whose bits are set.
-/
noncomputable section
namespace WLMI.Flag
open Function LV Model Model.Build
variable {K X Y : Type} [Field K] [DecidableEq K] {l n m t b : ℕ}

abbrev Word (l : ℕ) := Fin l → Bool
abbrev Alphabet (K : Type) (l : ℕ) := Fin l → K
abbrev Message (K : Type) (n l : ℕ) := Alphabet K l × Ask K n

def letter (s : Alphabet K l) (v : Word l) :=
  sumRange fun i => if v i then s i else 0

def Distinct (s : Alphabet K l) := Injective (letter s)

theorem word_card (l : ℕ) : Fintype.card (Word l) = 2^l := by simp [Word]

def letterCode : Build K (fun z : Alphabet K l × Word l => letter z.1 z.2) (10+100*l) := by
  apply Build.limit
  · unfold letter sumRange
    apply Build.fold <;> chrom
  · norm_num; omega

def drawCode : Build K (fun z : Alphabet K l × Vec (Word l) m => letter z.1 ∘ z.2)
    (1+m*(100+100*l)) := by
  apply Build.limit
  · apply table
    simp only [comp_apply]
    apply Build.seq (q:=letterCode) (f:=fun z : (Alphabet K l × Vec (Word l) m) × Fin m =>
      (z.1.1,z.1.2 z.2))
    chrom
  · ring_nf; omega

def randomize {f : X × Vec (Word l) m → Y} (A : Build K f t) : Jet K X Y :=
  ⟨_,.array m (.array l .fair),A.program⟩

@[simp] theorem cost_randomize {f : X × Vec (Word l) m → Y} (A : Build K f t) :
    (randomize A).cost = 1+m*((1+l*(1+3))+3) := rfl

theorem randomize_ok {f : X × Vec (Word l) m → Y} (A : Build K f t) {x : X}
    {P : Y → Prop} (hy : Usually (Fintype.card (Word l)) (fun v => P (f (x,v))) b) :
    (randomize A).Gives l x b t P := by
  rw [word_card] at hy
  apply Usually.map hy
  intro u hu
  change P (A.program.run (x,u)).1 ∧ (A.program.run (x,u)).2 ≤ t
  exact ⟨(A.spec (x,u)).1.symm ▸ hu,(A.spec (x,u)).2⟩

def offer (x : Message K (n+m) l) (v : Vec (Word l) (n+m)) : Message K n l :=
  (x.1,quotient x.2.1 (letter x.1 ∘ v),headV x.2.2.1,headV x.2.2.2.1,x.2.2.2.2)

def offerCode (T : Glass K (n+m) t) :
    Build K (fun z : Message K (n+m) l × Vec (Word l) (n+m) =>
      (offer z.1 z.2 : Message K n l)) (3000*(n+m+1)^2+100*(n+m)*l+t) := by
  apply Build.limit
  · let h := atom (.fst (X:=Message K (n+m) l) (Y:=Vec (Word l) (n+m))) (K:=K)
    let v := (pair h.proj₁ (atom .snd)).seq drawCode
    exact pair h.proj₁ (pair ((pair h.proj₂.proj₁ v).seq (quotientCode T))
      (pair (h.proj₂.proj₂.proj₁.seq headCode)
        (pair (h.proj₂.proj₂.proj₂.proj₁.seq headCode) h.proj₂.proj₂.proj₂.proj₂)))
  · ring_nf; omega

def invited (s : Alphabet K l) (A : Family K (n+m)) (a h : Colors (n+m)) (w : Wt (n+m))
    (ρ : ℝ) (y : Message K n l) :=
  ∃ D, Protected A D a ∧ y = (s,D,headV w,headV h,ρ)

theorem offer_ok (T : Glass K (n+m) t) {s : Alphabet K l} {A : Family K (n+m)}
    {a h : Colors (n+m)} {w : Wt (n+m)} {ρ : ℝ}
    (hs : Distinct s) (ha : law A (pick a)) :
    (randomize (offerCode T)).Gives l (s,A,w,h,ρ) (firstRisk n m)
      (3000*(n+m+1)^2+100*(n+m)*l+t) (invited s A a h w ρ) := by
  apply randomize_ok
  exact (first_ok (n:=n) (m:=m) hs ha).map fun _ hx => ⟨_,hx,rfl⟩

end WLMI.Flag
end

/-! # Constructing the scalar alphabet from one by repeated doubling -/
noncomputable section
namespace WLMI.Flag
open Model Model.Build Finset
variable {K X : Type} [Field K] [DecidableEq K] {l : ℕ}

def numeral (v : Word l) : ℕ := ∑ i, if v i then 2^i.val else 0

theorem numeral_split (v : Word (l+1)) :
    numeral v = (if v 0 then 1 else 0)+2*numeral (fun i : Fin l => v i.succ) := by
  rw [numeral,Fin.sum_univ_succ,numeral,mul_sum]
  simp [pow_succ',mul_ite]

theorem numeral_lt (v : Word l) : numeral v < 2^l := by
  induction l with
  | zero => simp [numeral]
  | succ l ih =>
    rw [numeral_split,pow_succ]
    have := ih (fun i => v i.succ)
    split <;> omega

theorem numeral_injective (l : ℕ) : Function.Injective (@numeral l) := by
  induction l with
  | zero => exact fun x y _ => funext fun i => i.elim0
  | succ l ih =>
    intro x y h
    rw [numeral_split,numeral_split] at h
    have he : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy] at h ⊢ <;> omega
    rw [he] at h
    have hh := ih (show numeral (fun i : Fin l => x i.succ) =
      numeral (fun i : Fin l => y i.succ) by omega)
    funext i
    refine Fin.cases he (fun j => ?_) i
    exact congrFun hh j

def radix (K : Type) [Field K] (l : ℕ) : Alphabet K l := fun i => (2:K)^i.val

omit [DecidableEq K] in
theorem radix_read (v : Word l) : letter (radix K l) v = (numeral v : K) := by
  simp [letter,sumRange_eq,radix,numeral]

def Room (K : Type) [Field K] (l : ℕ) :=
  ∀ i j : ℕ, i < 2^l → j < 2^l → (i:K) = (j:K) → i = j

omit [DecidableEq K] in
theorem Room.distinct (h : Room K l) : Distinct (radix K l) := by
  intro u v he
  rw [radix_read,radix_read] at he
  exact numeral_injective _ (h _ _ (numeral_lt _) (numeral_lt _) he)

omit [DecidableEq K] in
theorem Room.of_char_zero [CharZero K] (l : ℕ) : Room K l :=
  fun _ _ _ _ h => Nat.cast_injective h

omit [DecidableEq K] in
theorem powers (l : ℕ) (x : K) (i : Fin l) :
    produce (fun y : K => (y,y+y)) l x i = x*2^i.val := by
  induction l generalizing x with
  | zero => exact i.elim0
  | succ l ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [produce]
    · simp [produce,ih,pow_succ]
      ring

def radixCode (l : ℕ) : Build K (fun _ : X => radix K l) (10+20*l) := by
  apply Build.limit
  · apply (Build.emit (K:=K) (X:=X) (g:=fun _ y => (y,y+y)) l (atom .kone)
      (pair (atom .snd) (kadd (atom .snd) (atom .snd)))).equal
    intro _
    funext i
    simp [powers,radix]
  · omega

end WLMI.Flag
end

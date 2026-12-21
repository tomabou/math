import WLMI.Weights.Scales

/-! # Cost of the scale search, including failed tests -/
noncomputable section
namespace WLMI.Flag
open Function Model Model.Build
variable {K X : Type} [Field K] [DecidableEq K] {n b J j D t : ℕ}

def lowerCode {f : X → ℝ} (D : ℕ) (p : Build K f t) :
    Build K (fun x => lowerScale D (f x)) (t+10+20*D) :=
  (rd p (powerOfTwo D)).limit (by omega)

def lastCode (D : ℕ) : Build K (@atLimit n D) (250+40*D) := by
  apply Build.limit
  · let v := lowerCode D (atom (.snd (X:=Price n) (Y:=Price n × Wt n × ℝ × ℝ))
      (K:=K)).proj₂.proj₂.proj₂
    exact Build.cond (rle v (atom .snd).proj₂.proj₂.proj₁)
      (pair (atom .yes) (pair (atom .snd).proj₁ (atom .snd).proj₂.proj₂.proj₁))
      (pair (atom .no) (pair (atom .snd).proj₁ v))
  · omega

def askFitCode (f : Fitter K n b J) :
    Build K (questionAt f) (1000*(n+1)+graphTime n b J) := by
  apply Build.limit
  · exact (pair (atom .fst)
      ((pair (atom .snd).proj₂.proj₁ (atom .snd).proj₁).seq residualCode)).seq f.code
  · omega

def nextCode (D : ℕ) : Build K (@tryNext n D) (200+20*D) := by
  apply Build.limit
  · exact pair (atom .fst) (pair (atom .snd).proj₁ (pair (atom .snd).proj₂.proj₁
      (pair (atom .snd).proj₂.proj₂.proj₁ (lowerCode D (atom .snd).proj₂.proj₂.proj₂))))
  · omega

abbrev Question (n : ℕ) := Plot n × Fit n

def useFitCode (D : ℕ) {go : Plot n → Target n} (p : Build K go t) :
    Build K (fun z : Question n =>
      if z.2.2 ≤ lowerScale D z.1.2.2.2.2 then choose z.1.2.1 z.2.1 (lowerScale D z.1.2.2.2.2)
      else go (tryNext D z.1)) (2000*(n+1)+70*D+t) := by
  apply Build.limit
  · let v := lowerCode D (atom (.fst (X:=Plot n) (Y:=Fit n)) (K:=K)).proj₂.proj₂.proj₂.proj₂
    exact Build.cond (rle (atom .snd).proj₂ v)
      (pair (atom .no)
        (pair ((pair (atom .fst).proj₂.proj₁ (atom .snd).proj₁).seq addPaint) v))
      (((atom .fst).seq (nextCode D)).seq p)
  · omega

def withFitCode (D : ℕ) (f : Fitter K n b J) {go : Plot n → Target n} (p : Build K go t) :
    Build K (withFit D f go) (4000*(n+1)+graphTime n b J+100*D+t) := by
  apply Build.limit
  · exact Build.cond
      (rle (lowerCode D (atom .snd).proj₂.proj₂.proj₂) (atom .snd).proj₂.proj₂.proj₁)
      (pair (atom .yes) (pair (atom .snd).proj₁ (atom .snd).proj₂.proj₂.proj₁))
      ((pair (atom .copy) (askFitCode f)).seq (useFitCode D p))
  · omega

def planFee (n J D : ℕ) := 40000000000*(n+1)^2*(J+1)^2 + 100*D

theorem graph_le (hb : b ≤ n) : graphTime n b J ≤ graphTime n n J := by
  unfold graphTime; gcongr

theorem graph_paid (n J D : ℕ) :
    4000*(n+1)+graphTime n n J+100*D ≤ planFee n J D := by
  unfold graphTime planFee; ring_nf; omega

def planCode (D : ℕ) (f : Families K n J) (j b : ℕ) :
    Build K (plan D f j b) ((j+1)*planFee n J D) := by
  have hh : 250+40*D ≤ planFee n J D := by have := graph_paid n J D; omega
  induction j generalizing b with
  | zero =>
    exact ((lastCode D).equal (g:=plan D f 0 b) fun _ => rfl).limit (by simpa using hh)
  | succ j ih =>
    by_cases hb : b < n
    · apply ((withFitCode D (f b hb.le) (ih (2*b))).equal
        (g:=plan D f (j+1) b) (by intro x; rw [plan,dite_eq_left hb])).limit
      rw [Nat.succ_mul (j+1)]
      have := graph_paid n J D
      have := graph_le (J:=J) hb.le
      omega
    · exact ((lastCode D).equal (g:=plan D f (j+1) b)
        (by intro x; rw [plan,dite_eq_right hb])).limit (by rw [Nat.succ_mul (j+1)]; omega)

end WLMI.Flag
end

/-!
# Precision contracts for recursive calls

The four exponents describe the permitted input loss, final dual error,
minimum gap at removed exchanges and final residual, in that order.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open LV Model

structure Policy where
  debt : ℕ
  error : ℕ
  margin : ℕ
  span : ℕ

def amp (i : ℕ) := (2:ℝ)^i
theorem amp_pos (i : ℕ) : 0 < amp i := by unfold amp; positivity
theorem amp_one (i : ℕ) : 1 ≤ amp i := one_le_pow₀ (by norm_num)
theorem amp_mono {i j : ℕ} (h : i ≤ j) : amp i ≤ amp j :=
  pow_le_pow_right₀ (by norm_num) h

abbrev Range := Option ℕ
def Admits (g : Range) (τ : ℝ) (w : Wt n) :=
  match g with
  | none => True
  | some d => Layer.Within (amp d * τ) w

variable {K : Type} [Field K] [DecidableEq K] {n m l g t b c q r : ℕ}
  {P Q : Policy} {A : Family K n} {w : Wt n} {a h : Colors n}
  {d : Memo n} {s : Reply K n} {τ ρ E H : ℝ} {u p : Price n} {z : Alphabet K l}

def Answers (P : Policy) (A : Family K n) (w : Wt n) (a h : Colors n) (τ : ℝ) (d : Memo n) :=
  Success (law A) w a h d (amp P.span*τ) (amp P.error*τ) (amp P.margin*τ)

def Feeds (P : Policy) (A : Family K n) (w : Wt n) (a : Colors n) (τ : ℝ) :=
  Aim (law A) w a (amp P.debt*τ)

def Advance (P : Policy) (A : Family K n) (w : Wt n) (a h : Colors n)
    (ρ : ℝ) (s : Reply K n) :=
  ∃ H B, Worked A w a h s (amp P.span*ρ) H B ∧ 0 ≤ H ∧
    amp P.margin*ρ+n*(H+amp P.margin*ρ) ≤ B

theorem Feeds.loosen (hf : Feeds P A w a τ) (hτ : τ ≤ ρ) :
    Feeds P A w a ρ := Aim.relax hf (mul_le_mul_of_nonneg_left hτ (amp_pos _).le)

theorem Feeds.shift (hf : Feeds P A w a τ) (hp : Aligned (law A) p) (hu : Flat p u) :
    Feeds P A (w-diff u) a τ := Aim.shift hf hp hu (represented _)

theorem Advance.renew (hs : Advance P A (w-diff u) a h ρ s) (hp : Aligned (law A) p)
    (hu : Flat p u) : Advance P A w a h ρ (renew p u s) := by
  obtain ⟨H,B,hx,he,hm⟩ := hs
  exact ⟨H,B,Restricts.restore hx hp hu (represented _),he,hm⟩

theorem Advance.info (hs : Advance P A w a h ρ s) :
    Aligned (law s.1) s.2.1 ∧ Flat s.2.1 s.2.2.1 ∧ Close w s.2.2.1 (amp P.span*ρ) := by
  obtain ⟨_,_,hx,_⟩ := hs
  exact ⟨hx.face.aligned,hx.flat,hx.near⟩

theorem Advance.feed (hs : Advance P A w a h ρ s) (hf : Feeds P A w a τ) :
    Feeds P s.1 w a τ := by
  obtain ⟨_,_,hx,_⟩ := hs
  exact Restricts.aim hx hf

theorem Advance.graft (hs : Advance P A w a h ρ s) (hτ : 0 ≤ τ) (ht : τ ≤ ρ)
    (hd : Answers P s.1 w a h τ d) :
    Answers P A w a h τ (Flag.graft (life P.error P.margin s h τ,d)) := by
  obtain ⟨H,B,hx,he,hm⟩ := hs
  apply spliceD_ok hx hd (mul_nonneg (amp_pos _).le hτ) (mul_nonneg (amp_pos _).le hτ) he
  apply le_trans _ hm
  have := amp_pos P.margin
  gcongr

structure Computes (p : Call K n l) (P : Policy) (window : Range) (t b : ℕ) : Prop where
  run : ∀ (z : Alphabet K l) (A : Family K n) (w : Wt n) (a h : Colors n) (τ : ℝ),
    Distinct z → 0 ≤ τ → Feeds P A w a τ → Admits window τ w →
      p.Gives l (z,A,w,h,τ) b t (Answers P A w a h τ)

structure Reduces (p : Return K n l) (P : Policy) (window : Range) (s t b : ℕ) : Prop where
  run : ∀ (z : Alphabet K l) (A : Family K n) (w : Wt n) (a h : Colors n) (τ : ℝ),
    Distinct z → 0 ≤ τ → Feeds P A w a τ → Admits window τ w →
      (outliers w τ).card ≤ s → p.Gives l (z,A,w,h,τ) b t (Advance P A w a h τ)

structure DigitsOK (P : Policy) (n : ℕ) : Prop where
  error : amp P.debt+3*n ≤ amp P.error
  gap : amp P.debt+3*n ≤ amp P.margin
  span : (2*n:ℝ)*amp P.margin ≤ amp P.span

structure FitsPolicy (P Q : Policy) (n q : ℕ) : Prop where
  loss : amp P.debt + n ≤ amp Q.debt
  room : amp Q.span ≤ amp P.span
  space : amp q*(2*n:ℝ) ≤ amp Q.margin
  gap : amp P.margin + n*(amp Q.error+2+amp P.margin) ≤ amp q-(amp Q.error+2)

variable (M : MM.Shapes) (S : MM.Square)

def digits (P : Policy) (hn : 0 < n) (g l : ℕ) : Call K n l :=
  (digitSplit M S hn g l P.margin).input (Model.Build.atom .snd)

@[simp] theorem digits_cost (P : Policy) (hn : 0 < n) :
    (digits (K:=K) M S P hn g l).cost ≤ 40*(n+n)*(Rapid.bins (n+n)+1)*(l+1) :=
  digit_tape (K:=K) M S hn g l P.margin

theorem digits_ok (hn : 0 < n) (ho : DigitsOK P n) (g : ℕ) :
    Computes (digits (K:=K) M S P hn g l) P (some g)
      (2+costDigits M S n g l P.margin+3) (riskDigits n g) := by
  constructor
  intro z A w a h τ _ ht ha hw
  have hh : 0 ≤ amp P.debt*τ := mul_nonneg (amp_pos _).le ht
  have hs : amp P.debt*τ+3*n*τ ≤ amp P.margin*τ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right ho.gap ht
  apply Jet.Gives.input
  apply (digitSplit_ok M S hn (k:=g) (q:=P.margin) (h:=h) hw ha ht hh hs).weaken _ le_rfl le_rfl
  intro d hd
  apply hd.weaken
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ho.span ht
  · rw [← add_mul]; exact mul_le_mul_of_nonneg_right ho.error ht
  · exact le_rfl

end WLMI.Flag
end

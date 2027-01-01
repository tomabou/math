import WLMI.Weights.Represent
import WLMI.Weights.Scales
import WLMI.Blocking.ClassMark

/-! # Extending a fit from the sample and pricing isolated endpoints -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}
open WLMI.Flag
variable {p v : Price n} {C : Finset ℝ} {q : Mask n} {w : Wt n} {r : ℕ}
variable {f : Fin m → Fin n} {z : Fit m} {A D : ℝ}

def clean (q : Mask n) (w : Wt n) (v : Price n) : Price n :=
  fun e => if q e then v e else if !e.2 && !q (e.1,true) then 0 else
    (if e.2 then w e.1 else -w e.1) +
      (if q (e.1,!e.2) then v (e.1,!e.2) else 0)

theorem clean_flat (hp : Small p q r) (hv : Flat p v) :
    Flat p (clean q w v) := by
  intro i j he
  by_cases h : i = j
  · rw [h]
  · have hi : q i = true := by
      cases hi : q i
      · exact (h (hp.alone _ _ hi he)).elim
      · rfl
    have hj : q j = true := by
      cases hj : q j
      · exact (h (hp.alone _ _ hj he.symm).symm).elim
      · rfl
    simp [clean,hi,hj,hv _ _ he]

theorem cleaned (q : Mask n) (w : Wt n) (v : Price n) (hd : 0 ≤ D) :
    outliers (w-diff (clean q w v)) D = bad q w v D := by
  ext i
  cases h : q (i,false) <;> cases g : q (i,true) <;>
    simp [outliers,active,bad,clean,diff,h,g] <;>
    first | linarith | (ring_nf; simp)

theorem clean_bound (q : Mask n) (ha : 0 ≤ A) (hw : ∀ e, |w e| ≤ A)
    (hv : ∀ i, |v i| ≤ 2*m*A) (hm : m < n) (i) :
    |clean q w v i| ≤ 2*n*A := by
  have he : A+2*m*A ≤ 2*n*A := by
    rw [← one_mul A,← mul_assoc,← mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_right (show (m:ℝ)+1 ≤ n by exact_mod_cast hm) ha]
  unfold clean
  split
  · exact (hv i).trans ((le_add_of_nonneg_left ha).trans he)
  · split
    · rw [abs_zero]; positivity
    apply le_trans (abs_add_le ..)
    apply le_trans _ he
    apply add_le_add
    · split <;> simpa using hw i.1
    · split
      · exact hv _
      · rw [abs_zero]; positivity

def narrow (f : Fin m → Fin n) (p : Price n) : Price m := fun e => p (f e.1,e.2)
def spread (p : Price n) (f : Fin m → Fin n) (z : Fit m) : Price n :=
  fun i => lookup (narrow f p) z.1 (p i)
def restore (p : Price n) (q : Mask n) (w : Wt n) (f : Fin m → Fin n) (z : Fit m) : Fit n :=
  (clean q w (spread p f z),z.2)

theorem spread_flat (p : Price n) (f : Fin m → Fin n) (z : Fit m) : Flat p (spread p f z) :=
  fun _ _ he => congrArg (lookup (narrow f p) z.1) he

theorem spread_small (p : Price n) (f : Fin m → Fin n) (ha : 0 ≤ A)
    (hz : ∀ j, |z.1 j| ≤ 2*m*A) (i) : |spread p f z i| ≤ 2*m*A := by
  unfold spread lookup high
  cases h : Flag.seek z.1 (fun j => decide (narrow f p j = p i)) with
  | none => simp; positivity
  | some u => simp [(high_mem h).2]; exact hz _

theorem narrow_flat (f : Fin m → Fin n) (hv : Flat p v) :
    Flat (narrow f p) (narrow f v) := fun _ _ he => hv _ _ he

theorem count_out (w : Wt n) (v : Price n) (f : Fin m → Fin n) (D : ℝ) :
    count (outliers (w-diff v) D) f =
      #(outliers (w ∘ f-diff (narrow f v)) D) := by
  unfold count outliers
  congr 1; ext i; rw [mem_filter,mem_filter,mem_filter]; simp [diff,narrow]

theorem down_bound (hv : Flat (narrow f p) z.1) :
    count (bad q w (spread p f z) z.2) f ≤
      #(outliers (w ∘ f-diff z.1) z.2) := by
  have he : narrow f (spread p f z) = z.1 := funext fun i => lookup_eq hv i
  rw [← he,← count_out]
  exact card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,
    (mem_filter.mp (mem_filter.mp h).2).1⟩)

theorem restored (hp : Small p q r) (hm : m < n) (hf : Represents p q w b J f)
    (hz : Fits (narrow f p) (w ∘ f) (allowance n m b) J z) :
    Fits p w b (128*J) (restore p q w f z) := by
  refine ⟨clean_flat hp (spread_flat p f z),hz.nonneg,?_,?_,?_⟩
  · unfold restore
    rw [cleaned _ _ _ hz.nonneg]
    exact (hf _ (spread_flat p f z) _).2 ((down_bound hz.plain).trans hz.exceptions)
  · intro A ha hw
    exact clean_bound q ha hw (spread_small _ _ ha (hz.small ha (fun e => hw _))) hm
  · intro hd v hv
    let D := z.2 / Ball.factor (n+n)
    have hn : 0 ≤ D := div_nonneg hz.nonneg (by unfold Ball.factor; positivity)
    have he : D ≤ z.2 / Ball.factor (m+m) :=
      div_le_div_of_nonneg_left hz.nonneg (by unfold Ball.factor; positivity)
        (by unfold Ball.factor; gcongr)
    have hl := hz.hard hd _ (narrow_flat f (clean_flat (w:=w) hp hv))
    apply lt_of_not_ge
    intro hc
    have hy : #(bad q w v D) ≤ b := (card_le_card (filter_subset ..)).trans hc
    have hh := (hf v hv D).1 hy
    rw [← cleaned _ _ _ hn,count_out] at hh
    exact hl.not_ge ((threshold_mono _ he).trans hh)

end WLMI.Survey
end

/-! # Charging both sample restriction and extension to all endpoints -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}
open WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {r : ℕ} {T : Finset (Fin n)}
open Model Model.Build
variable {p : Price n} {q : Mask n} {w : Wt n} {g D t j H : ℕ} {ρ τ F : ℝ}

abbrev Draws (n m : ℕ) := Fin m → Ticket n
abbrev Instance (n : ℕ) := Price n × Mask n × Wt n
abbrev Sample (n m : ℕ) := Instance n × Draws n m
abbrev Selected (n m : ℕ) := Instance n × (Fin m → Fin n)
abbrev Joined (n m : ℕ) := Selected n m × Fit m

def cleanCode : Build K (fun z : Mask n × Wt n × Price n => clean z.1 z.2.1 z.2.2)
    (3000*(n+1)) := by
  apply Build.limit
  · unfold clean; apply colorTable; chrom
  · norm_num; omega

def indexCode (hn : 0 < n) :
    Build K (fun v : Draws n m => index hn ∘ v) (300*(m+1)*(size n+1)) := by
  apply Build.limit
  · exact table ((Build.read (atom .fst) (atom .snd)).seq (oneCode hn))
  · ring_nf; omega

def narrowCode : Build K (fun z : Selected n m =>
    (narrow z.2 z.1.1,z.1.2.2 ∘ z.2)) (1000*(m+1)) := by
  apply Build.limit
  · apply pair
    · unfold narrow; apply colorTable; chrom
    · apply table; simp only [Function.comp_apply]; chrom
  · norm_num; omega

def spreadCode (hm : 0 < m) : Build K (fun z : Joined n m =>
    spread z.1.1.1 z.1.2 z.2) (30000*(m+n+1)*(Ordering.levels (m+m)+1)) := by
  apply Build.limit
  · exact (pair (pair ((atom .fst).seq narrowCode).proj₁ (atom .snd).proj₁)
      (atom .fst).proj₁.proj₁).seq (Far.bookCode hm)
  · ring_nf; omega

def restoreCode (hm : 0 < m) : Build K
    (fun z : Joined n m => restore z.1.1.1 z.1.1.2.1 z.1.1.2.2 z.1.2 z.2)
    (40000*(m+n+1)*(Ordering.levels (m+m)+1)) := by
  apply Build.limit
  · exact pair ((pair (atom .fst).proj₁.proj₂.proj₁
      (pair (atom .fst).proj₁.proj₂.proj₂ (spreadCode hm))).seq cleanCode)
      (atom .snd).proj₂
  · ring_nf; omega

def sampleTime (n m J : ℕ) :=
  100000*(n+m+1)*(J+1)+graphTime m m J

structure Trial (K : Type) [Field K] [DecidableEq K] (n m r b J l : ℕ) where
  eval : Sample n m → Fit n
  code : Build K eval (sampleTime n m J)
  ok : ∀ p q w, Small p q r →
    Usually (2^l) (fun v : Draws n m => Fits p w b (128*J) (eval ((p,q,w),v))) 1

structure Room (n m r k J l : ℕ) : Prop where
  pos : 0 < m
  fits : m ≤ n
  bits : n+n+n ≤ 2^J
  levels : 0 < J
  enough : m < n → n*demand r J l ≤ m*k

theorem bigger {v : Fit n} (hv : Fits p w b J v) :
    Fits p w b (128*J) v :=
  ⟨hv.plain,hv.nonneg,hv.exceptions.trans (Nat.mul_le_mul_left _ (by unfold Ball.quota; omega)),
    hv.small,hv.hard⟩

def trial (R : Room n m r k J l) (hb : k ≤ b) (hd : b ≤ n) :
    Trial K n m r b J l := by
  have hm := R.pos
  have hm' := R.fits
  have hj := R.bits
  have hn : 0 < n := by omega
  by_cases h : m = n
  · subst m
    let A : Fitter K n b J := fitter hn (by omega) hj R.levels
    refine ⟨fun z => A.fit z.1.1 z.1.2.2,?_,fun p q w _ =>
      always (fun _ => bigger (A.spec p w))⟩
    exact ((pair (atom .fst).proj₁ (atom .fst).proj₂.proj₂).seq A.code).limit
      (by have := graph_le (J:=J) hd; unfold sampleTime; ring_nf; omega)
  · have h : m < n := by omega
    let A : Fitter K m (allowance n m b) J :=
      fitter hm ((min_le_left ..).trans (by omega)) (by omega) R.levels
    let run (z : Selected n m) :=
      let y := A.fit (narrow z.2 z.1.1) (z.1.2.2 ∘ z.2)
      restore z.1.1 z.1.2.1 z.1.2.2 z.2 y
    refine ⟨fun z => run (z.1,index hn ∘ z.2),?_,?_⟩
    · apply Build.limit
      · exact ((pair (atom .fst) ((atom .snd).seq (indexCode hn))).seq
          (pair (atom .copy) (narrowCode.seq A.code))).seq (restoreCode hm)
      · have h₁ : Ordering.levels (m+m) ≤ J := Nat.clog_le_of_le_pow (by omega)
        have h₂ : size n ≤ J := Nat.clog_le_of_le_pow (by omega)
        have h₃ := graph_le (J:=J) (min_le_left m (8*share n m b))
        change graphTime m (allowance n m b) J ≤ _ at h₃
        unfold sampleTime
        have ha := Nat.mul_le_mul_left (m+n+1) h₁
        have hb := Nat.mul_le_mul_left (m+1) h₂
        ring_nf at ha hb ⊢; omega
    · intro p q w hp
      apply (universal hn hp w ((R.enough h).trans (Nat.mul_le_mul_left _ hb)) R.levels hj).map
      intro v hv
      exact restored hp h hv (A.spec _ _)

end WLMI.Survey
end

/-! # Reusing one sample for all doubling tests

Only the budget and the tested threshold change if a test fails.
The probability estimate is simultaneous for these fixed trials.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}
open WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {r : ℕ} {T : Finset (Fin n)}
open Model Model.Build
variable {p : Price n} {q : Mask n} {w : Wt n} {g D t j H : ℕ} {ρ τ F : ℝ}

abbrev Check (n m : ℕ) := (Plot n × Mask n) × Draws n m

def question (x : Check n m) : Sample n m :=
  ((x.1.1.1,x.1.2,x.1.1.2.2.1 - diff x.1.1.2.1),x.2)
def descend (D : ℕ) (x : Check n m) : Check n m := ((tryNext D x.1.1,x.1.2),x.2)

def step (D : ℕ) (f : Sample n m → Fit n) (go : Check n m → Target n)
    (x : Check n m) : Target n :=
  let σ := lowerScale D x.1.1.2.2.2.2
  if σ ≤ x.1.1.2.2.2.1 then Flag.halt x.1.1.2.1 x.1.1.2.2.2.1
  else
    let y := f (question x)
    if y.2 ≤ σ then Flag.choose x.1.1.2.1 y.1 σ else go (descend D x)

variable (K : Type) [Field K] [DecidableEq K] (R : Room n m r k J l)
def forecast (D : ℕ) : (j b : ℕ) → k ≤ b → Check n m → Target n
  | 0, _, _, x => atLimit D x.1.1
  | j+1, b, hb, x =>
    if h : b < n then step D (trial (K:=K) R hb h.le).eval (forecast D j (2*b) (by omega)) x
    else atLimit D x.1.1

theorem forecast_ok {z : Price n} (hp : Small p q r) (hb : k ≤ b) :
    Usually (2^l) (fun v : Draws n m =>
      Ready p z w τ ρ F D k b j (128*J) H g →
      GoalScale p w F τ k H (128*J) g
        (forecast K R D j b hb (((p,z,w,τ,ρ),q),v))) j := by
  induction j generalizing b ρ with
  | zero =>
    apply always; intro v h
    rw [forecast]
    exact h.endHere (by simpa using h.length)
  | succ j ih =>
    by_cases h : b < n
    · let A : Trial K n m r b J l := trial R hb h.le
      have ha := A.ok p q (w-diff z) hp
      apply ((ih (ρ:=lowerScale D ρ) (b:=2*b) (by omega)).and ha).map
      rintro v ⟨hn,hv⟩ hr
      rw [forecast,dite_eq_left h]
      simp only [step]
      split
      · exact hr.small (by assumption)
      · rename_i he
        by_cases hu : ((trial (K:=K) R hb h.le).eval (question (((p,z,w,τ,ρ),q),v))).2 ≤ lowerScale D ρ
        · rw [ite_eq_left hu]; exact hr.accept (lt_of_not_ge he) hv hu
        · rw [ite_eq_right hu]; exact hn (hr.next hv (lt_of_not_ge hu))
    · apply always
      intro v hr
      rw [forecast,dite_eq_right h]
      exact hr.endHere (le_of_not_gt h)

variable {K}
def stepCost (n m J D : ℕ) := 10000*(n+1)+sampleTime n m J+200*D

def stepCode (D : ℕ) {f : Sample n m → Fit n} {go : Check n m → Target n}
    (A : Build K f (sampleTime n m J)) (B : Build K go t) :
    Build K (step D f go) (stepCost n m J D+t) := by
  let u := atom (.fst (X:=Plot n × Mask n) (Y:=Draws n m)) (K:=K)
  let z := u.proj₁
  let v := lowerCode D z.proj₂.proj₂.proj₂.proj₂
  let h := pair (pair z.proj₁ (pair u.proj₂
    ((pair z.proj₂.proj₂.proj₁ z.proj₂.proj₁).seq residualCode))) (atom .snd)
  let x := atom (.fst (X:=Check n m) (Y:=Fit n)) (K:=K)
  let a := x.proj₁.proj₁
  let d := lowerCode D a.proj₂.proj₂.proj₂.proj₂
  apply Build.limit
  · exact Build.cond (rle v z.proj₂.proj₂.proj₂.proj₁)
      (pair (atom .yes) (pair z.proj₂.proj₁ z.proj₂.proj₂.proj₂.proj₁))
      ((pair (atom .copy) (h.seq A)).seq
        (Build.cond (rle (atom .snd).proj₂ d)
          (pair (atom .no) (pair ((pair a.proj₂.proj₁ (atom .snd).proj₁).seq addPaint) d))
          ((pair (pair (a.seq (nextCode D)) x.proj₁.proj₂) x.proj₂).seq B)))
  · unfold stepCost; omega

def price (n m J D j : ℕ) := (j+1)*stepCost n m J D
def compiled (D j b : ℕ) (hb : k ≤ b) : Build K (forecast K R D j b hb) (price n m J D j) := by
  have hh : 4+ (250+40*D) ≤ stepCost n m J D := by unfold stepCost; omega
  induction j generalizing b with
  | zero =>
    simp only [forecast,price,zero_add,one_mul]
    exact ((atom .fst).proj₁.seq (lastCode D)).limit hh
  | succ j ih =>
    simp only [forecast,price,Nat.succ_mul (j+1)]
    by_cases h : b < n
    · simp only [dite_eq_left h]
      exact (stepCode D (trial R hb h.le).code (ih (2*b) (by omega))).limit
        (by unfold price; omega)
    · simp only [dite_eq_right h]
      exact ((atom .fst).proj₁.seq (lastCode D)).limit (by omega)

end WLMI.Survey
end

/-! # Splitting off red loops and blue coloops -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}
open WLMI.Flag
variable {p v : Price n} {C : Finset ℝ} {q : Mask n} {w : Wt n} {r : ℕ}
open Matrix Gauss Skin
variable {K : Type} [Field K] {A : Pack K n r} {a : Colors n} {t u' : ℕ}
  {i j : Fin n} {e : Color (Fin n)}

open scoped Classical in
def visible (A : Pack K n r) : Mask n :=
  fun e => if e.2 then decide (∃ i, Skin.red A i e.1 ≠ 0)
    else decide (∃ j, Skin.red A e.1 j ≠ 0)

def marker (q : Mask n) : Price n :=
  fun e => if q e then 0 else ((tag e).val:ℝ)+1

theorem alone {i j : Color (Fin n)} (hi : q i = false)
    (he : lex p (marker q) i = lex p (marker q) j) : i = j := by
  have hh := ((lex_order _ _).same.mp he).2
  cases hj : q j
  · have ht : tag i = tag j := by
      apply Fin.ext; simpa [marker,hi,hj] using hh
    simpa using congrArg untag ht
  · simp [marker,hi,hj] at hh
    linarith

theorem red_col : visible A (i,true) = true ↔ ∃ k, Skin.red A k i ≠ 0 := by
  classical
  simp [visible]
theorem red_row : visible A (i,false) = true ↔ ∃ k, Skin.red A i k ≠ 0 := by
  classical
  simp [visible]

variable {f g : Tuple (Fin n)}

theorem private_col (hf : law (view A) f) (hc : visible A (f i) = false) : (f i).2 = false := by
  obtain ⟨σ,hσ⟩ := matching (A:=view A) (f:=f) hf
  have hg := hσ i
  cases hd : f i with
  | mk j b =>
    rw [hd] at hc hg
    cases b
    · rfl
    · exact (Bool.noConfusion (hc.symm.trans (red_col.mpr ⟨_,hg⟩)))

theorem private_row (hf : law (view A) f) (hc : visible A (i,false) = false) :
    ∃ j, f j = (i,false) := by
  have hx (k) : Skin.red A i k = 0 := by
    by_contra h; exact Bool.noConfusion (hc.symm.trans (red_row.mpr ⟨k,h⟩))
  obtain ⟨σ,hσ⟩ := matching (A:=view A) (f:=f) hf
  obtain ⟨j,hj⟩ := σ.surjective i
  have hg := hσ j
  rw [hj] at hg
  refine ⟨j,?_⟩
  cases hd : f j with
  | mk k b =>
    rw [hd] at hg
    cases b
    · simp [hx,one_apply] at hg
      rw [hg]
    · exact (hg (hx k)).elim

theorem stable_marker (hf : law (view A) f) (hm : law (view A) (Function.update f i e))
    (hv : visible A (f i) = false) : f i = e := by
  have he : ((f i).1,false) = f i := Prod.ext rfl (private_col hf hv).symm
  obtain ⟨j,hj⟩ := private_row hm (i:=(f i).1) (by rw [he]; exact hv)
  rw [he] at hj
  by_cases hi : j = i
  · simpa [hi] using hj.symm
  · rw [Function.update_of_ne hi] at hj
    exact (hi (unique_law _ hf hj)).elim

theorem marker_aligned (A : Pack K n r) :
    Aligned (law (view A)) (marker (visible A)) := by
  refine ⟨fun _ h => h,?_,fun _ _ _ h _ => h⟩
  intro f g hf hg
  obtain ⟨σ,hσ⟩ := represented (view A) hf hg
  let p := marker (visible A)
  change gain p g ≤ gain p f
  rw [gain,gain,← Equiv.sum_comp σ (fun i => p (f i))]
  apply le_of_eq; apply sum_congr rfl
  intro i _
  change p (g i) = p (f (σ i))
  have hh := hσ i
  cases ha : visible A (f (σ i))
  · rw [stable_marker hf hh ha]
  · cases hb : visible A (g i)
    · have h := stable_marker (i:=σ i) hh
        (e:=f (σ i)) (by simpa using hf) (by simpa using hb)
      simpa using congrArg p h
    · simp [p,marker,ha,hb]

theorem aligned (A : Pack K n r) (hp : Aligned (law (view A)) p) :
    Aligned (law (view A)) (lex p (marker (visible A))) :=
  hp.trans (marker_aligned A) (lex_order _ _) (represented _)

end WLMI.Survey
end

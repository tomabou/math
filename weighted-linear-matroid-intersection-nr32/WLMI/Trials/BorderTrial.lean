import WLMI.Trials.BorderOut
import WLMI.Random.JetFold
import WLMI.Trials.BonusCode
import WLMI.Random.Shared

/-! # A verified trial for one of the two padded objectives -/
noncomputable section
namespace WLMI.Border
open WLMI.Flag Model Model.Build LV Dummy
variable {K : Type} [Field K] [DecidableEq K] {r n l t b d c Z : ℕ}
  {z : Alphabet K l} {x : Points r} {D F : Tab K r n} {w : Wt n} {P : Policy}

abbrev dim (r n : ℕ) := Dummy.size r n + r
abbrev Full (K : Type) (r n : ℕ) := Input K r (Dummy.size r n)
abbrev Box (r n : ℕ) := Offer.Witness r (Dummy.size r n)
abbrev Inspect (K : Type) (r n : ℕ) := Full K r n × Box r n

def honest (D F : Tab K r n) (w : Wt n) (a : Lab r n) :=
  (∃ A : Tab K r n, Basic A a) ∧ FreeBest D F w (picked a)

def positive (y : Prices r) := Reduce.every fun i =>
  Reduce.every fun j => decide (0 ≤ y.1 i+y.2 j)

theorem positive_iff {y : Prices r} : positive y = true ↔ Floor y 0 := by
  simp [positive,Reduce.every_true,Floor]

def positiveCode : Build K (@positive r) (10+r*(50+100*r)) := by
  apply Build.limit
  · apply Reduce.everyCode
    apply Reduce.everyCode
    apply rle (atom .zero); chrom
  · ring_nf; omega

variable (E : Gauss.Rect K r r d) (R : MM.Product K r (Dummy.size r n) r c)

def inspect (v : Inspect K r n) : Option (Lab r n) :=
  if positive v.2.2 && Offer.accepts E v.1.1 v.1.2.1 v.1.2.2 0 v.2 then
    Option.some (trim v.2.1.1) else none

def judgeFee (r n d c : ℕ) := 1000*(r+1)^2+Offer.charge (Dummy.size r n) r d c

def judge (R : MM.Product K r (Dummy.size r n) r c) : Build K (fun v : Inspect K r n => inspect E v) (judgeFee r n d c) := by
  apply Build.limit
  · unfold inspect
    apply branch
    · apply Reduce.both
      · exact (atom .snd).proj₂.seq positiveCode
      · exact (pair (atom .fst) (pair (atom .zero) (atom .snd))).seq (Offer.acceptsCode E R)
    · exact Build.some ((atom .snd).proj₁.proj₁.seq trimCode)
    · exact atom .nil
  · unfold judgeFee Offer.charge
    repeat rw [max_eq_left (by omega)]
    ring_nf; omega

theorem sound {a : Lab r n} {y : Box r n}
    (h : inspect E ((side true x D,side false x F,weight r w),y) = Option.some a) :
    honest D F w a := by
  unfold inspect at h
  split at h
  · next h' =>
    cases h
    obtain ⟨hl,hv⟩ := Bool.and_eq_true _ _ |>.mp h'
    have hc := (Offer.accepts_iff E).mp hv
    let S := Offer.refresh E (side true x D) (side false x F) y.1
    have he := exact_free (S:=S) (D:=D) (F:=F) (x:=x) (w:=w) (z:=y.2) hc (positive_iff.mp hl)
    exact ⟨⟨_,trim_basic (n:=n) (a:=S.1.2) (A:=S.1.1) hc.valid.ba⟩,he⟩
  · contradiction

def Given (p : Full K r n) (y : Box r n) :=
  ∃ S, Fast.tags S = y.1 ∧ Offer.Credible p.1 p.2.1 p.2.2 0 S y.2

theorem enough (hx : Hits K x) {y : Box r n}
    (h : Given (r:=r) (n:=n) (side true x D,side false x F,weight r w) y) :
    inspect E ((side true x D,side false x F,weight r w),y) ≠ none := by
  obtain ⟨S,hs,hc⟩ := h
  have he := Offer.accepts_yes E hc
  rw [hs] at he
  have hf := positive_iff.mpr (floor_of_hits hx hc (b:=0) (by simp))
  simp only [inspect,hf,he,Bool.and_self,ite_true,ne_eq,not_false_eq_true,reduceCtorEq]

variable (hr : 0 < r)
  (A : Build K (fun _ : Full K r n => z) Z) (p : Call K (dim r n) l)

def first (hr : 0 < r) (n : ℕ) : Fin (Dummy.size r n) := ⟨0,hr.trans_le (size_ge ..)⟩

end WLMI.Border

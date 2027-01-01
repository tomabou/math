import WLMI.Scaling.LayerTheorem

/-! # A short certificate for a basis of a prescribed additive accuracy -/
noncomputable section
namespace WLMI.Offer
open Finset Model Layer Gauss
variable {K : Type} [Field K] {m n r d k h l N T : ℕ} {A D F : Tab K r n}
 {S : Pair K r n} {x y : Wt r} {w : Wt n} {z : Prices r} {a b : Lab r n}
 {i j u v : Fin r} {e f : Fin n} {R : Finset (Fin n)} {ε : ℝ}

def full (a : Lab r n) := ∀ i, a i ≠ none

theorem full_iff (ha : Basic A a) : full a ↔ (picked a).card = r := by
  have he := count_free ha
  have hb := ha.indep.card_le
  have hc : (univ.filter fun i => a i = none).card = 0 ↔ full a := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    simp [full]
  rw [← hc,he]
  omega

theorem filled (hf : full a) : ∃ b : Fin r → Fin n, ∀ i, a i = some (b i) := by
  have h (i : Fin r) : ∃ e, a i = some e := by
    cases hi : a i with
    | none => exact (hf i hi).elim
    | some e => exact ⟨e,rfl⟩
  exact Classical.axiomOfChoice h

theorem nonsingular (hr : Represents D A) (hb : Basic A a) (hf : full a) :
    (Fast.dress D a).det ≠ 0 ∧ (Fast.dress D a)*Matrix.of A = Matrix.of D := by
  obtain ⟨f,he⟩ := filled hf
  have ha : Indep D (picked a) := (hr.same _).mpr hb.indep
  let g : Fin r → picked a := fun i => ⟨f i,mem_picked.mpr ⟨i,he i⟩⟩
  have hg : Function.Injective g := fun i j hij =>
    hb.unique (he i) (by rw [he,show f j = f i from (congrArg Subtype.val hij).symm])
  let σ : Fin r ≃ picked a := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg,by rw [Fintype.card_fin,Fintype.card_coe,(full_iff hb).mp hf]⟩)
  have hm : Fast.dress D a = Matrix.of (fun i j => D i (σ j).val) := by
    ext i j; simp [Fast.dress,he,σ,g]
  have h₁ : Represents A D := fun J _ f c => (hr J f c).symm
  have h₂ : Reduce.Coordinates A f := fun i j => hb j _ (he j) i
  refine ⟨hm.symm ▸ (det_iff σ).mpr ha,?_⟩
  ext i e
  rw [hm]
  exact Reduce.rows_exact h₁ h₂ e i

variable [DecidableEq K] (E : Rect K r r m)

theorem recover (hr : Represents D A) (hb : Basic A a) (hf : full a) :
    Fast.refresh E D a = (A,a) := by
  obtain ⟨hg,hd⟩ := nonsingular hr hb hf
  refine Prod.ext ?_ rfl
  change E.inv (Fast.dress D a) * Matrix.of D = Matrix.of A
  rw [(E.spec _).inverse hg,← hd,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hg),Matrix.one_mul]

theorem represent (hb : Basic (Fast.refresh E D a).1 a) (hf : full a) :
    Represents D (Fast.refresh E D a).1 := by
  let U := E.inv (Fast.dress D a)
  have hu : U * Fast.dress D a = 1 := by
    ext i j
    rw [Matrix.one_apply]
    obtain ⟨f,he⟩ := filled hf
    simpa [Matrix.mul_apply,Fast.dress,he,Fast.refresh,MM.mul,U] using hb j (f j) (he j) i
  exact Normalize.represent (mul_eq_one_comm.mp hu) D

def discounted (w : Wt n) (ε : ℝ) : Wt n := fun e => w e - ε

structure Credible (D F : Tab K r n) (w : Wt n) (ε : ℝ) (S : Pair K r n)
    (z : Prices r) : Prop where
  valid : Valid D F S
  size : (picked S.1.2).card = r
  bound : Reduce.PricesOK S (discounted w ε) z
  equal : value z.1 z.2 ≤ wt w (picked S.1.2)

omit [DecidableEq K] in
theorem credible {v : Config K r n} (ho : Ordered D F w v) (hf : defect v.tab = 0) :
    Credible D F w 1 v.tab (v.X,v.Y) := by
  refine ⟨ho.closed.valid,(basis_iff.mp (ho.opt hf).1).2,?_,
    (full_eq ho.closed.valid ho.feasible rfl hf).le⟩
  exact fun _ _ _ h => sub_le_iff_le_add.mpr (ho.feasible.bound h)

end WLMI.Offer
end

/-! # Recompute the dictionaries from the original matrices before accepting -/
noncomputable section
namespace WLMI.Offer
open Finset Model Layer Gauss
variable {K : Type} [Field K] {m n r d k h l N T : ℕ} {A D F : Tab K r n}
 {S : Pair K r n} {x y : Wt r} {w : Wt n} {z : Prices r} {a b : Lab r n}
 {i j u v : Fin r} {e f : Fin n} {R : Finset (Fin n)} {ε : ℝ}
open Reduce
variable [DecidableEq K] (E : Rect K r r m)

def identity (A : Tab K r n) (i : Fin r) (e : Fin n) :=
  every fun j => decide (A j e - (if j = i then 1 else 0) = 0)

def goodSide (A : Tab K r n) (a : Lab r n) :=
  every fun i => ((a i).map (identity A i)).getD false

def agree (a b : Lab r n) := every fun e =>
  if locate a e = none then decide (locate b e = none)
  else if locate b e = none then false else true

theorem good_iff : goodSide A a = true ↔ Basic A a ∧ full a := by
  rw [goodSide,every_true]
  constructor
  · intro h
    constructor
    · intro i e hi j
      have hh := h i
      simp [hi,identity,every_true,sub_eq_zero] at hh
      exact hh j
    · intro i hi
      simpa [hi] using h i
  · rintro ⟨ha,hf⟩ i
    obtain ⟨f,he⟩ := filled hf
    simp [he,identity,every_true,ha i _ (he i)]

omit [DecidableEq K] in
theorem absent (ha : Basic A a) : locate a e = none ↔ e ∉ picked a := by
  constructor
  · intro h he
    obtain ⟨i,hi⟩ := mem_picked.mp he
    rw [locate_ok ha hi] at h; contradiction
  · intro h
    cases hi : locate a e with
    | none => rfl
    | some i => exact (h (mem_picked.mpr ⟨i,locate_mem hi⟩)).elim

omit [DecidableEq K] in
theorem agree_iff (ha : Basic A a) (hb : Basic D b) :
    agree a b = true ↔ picked a = picked b := by
  rw [agree,every_true]
  rw [Finset.ext_iff]
  apply forall_congr'
  intro e
  have hh : (e ∈ picked a ↔ e ∈ picked b) ↔ (locate a e = none ↔ locate b e = none) := by
    rw [absent ha,absent hb,not_iff_not]
  rw [hh]
  by_cases he : locate a e = none <;> by_cases hf : locate b e = none <;> simp [he,hf]

abbrev Witness (r n : ℕ) := Fast.Labels r n × Prices r

def refresh (D F : Tab K r n) (z : Fast.Labels r n) : Pair K r n :=
  (Fast.refresh E D z.1,Fast.refresh E F z.2)

def pretest (S : Pair K r n) (w : Wt n) (ε : ℝ) (z : Prices r) : Bool :=
  goodSide S.1.1 S.1.2 && goodSide S.2.1 S.2.2 && agree S.1.2 S.2.2 &&
    check S (discounted w ε) z && decide (value z.1 z.2 ≤ WLMI.total S.1.2 w)

def accepts (D F : Tab K r n) (w : Wt n) (ε : ℝ) (q : Witness r n) :=
  pretest (refresh E D F q.1) w ε q.2

theorem accepts_iff {q : Witness r n} :
    accepts E D F w ε q = true ↔ Credible D F w ε (refresh E D F q.1) q.2 := by
  unfold accepts pretest
  simp only [Bool.and_eq_true,good_iff,check_true,decide_eq_true_eq]
  let S := refresh E D F q.1
  constructor
  · rintro ⟨⟨⟨⟨⟨ha,hf⟩,⟨hb,hg⟩⟩,he⟩,ht⟩,hw⟩
    rw [ha.total] at hw
    exact ⟨⟨represent E ha hf,represent E hb hg,ha,hb,(agree_iff ha hb).mp he⟩,
      (full_iff ha).mp hf,ht,hw⟩
  · intro hc
    have ha := hc.valid.ba
    have hb := hc.valid.bb
    exact ⟨⟨⟨⟨⟨ha,(full_iff ha).mpr hc.size⟩,⟨hb,(full_iff hb).mpr
        (hc.valid.same ▸ hc.size)⟩⟩,(agree_iff ha hb).mpr hc.valid.same⟩,hc.bound⟩,
      by rw [ha.total];exact hc.equal⟩

theorem accepts_yes (hc : Credible D F w ε S z) :
    accepts E D F w ε (Fast.tags S,z) = true := by
  have ha := hc.valid.ba
  have hb := hc.valid.bb
  have he : refresh E D F (Fast.tags S) = S := by
    exact Prod.ext (recover E hc.valid.left ha ((full_iff ha).mpr hc.size))
      (recover E hc.valid.right hb ((full_iff hb).mpr (hc.valid.same ▸ hc.size)))
  rw [accepts_iff]
  dsimp only; rw [he]; exact hc

end WLMI.Offer
end

/-! # Unit-cost compilation of the certificate checker -/
noncomputable section
namespace WLMI.Offer
open Finset Model Layer Gauss
variable {K : Type} [Field K] {m n r d k h l N T : ℕ} {A D F : Tab K r n}
 {S : Pair K r n} {x y : Wt r} {w : Wt n} {z : Prices r} {a b : Lab r n}
 {i j u v : Fin r} {e f : Fin n} {R : Finset (Fin n)} {ε : ℝ}
open Reduce
variable [DecidableEq K] (E : Rect K r r m)
open Model.Build
variable {X : Type} {c : ℕ}

def goodCode : Build K (fun z : Side K r n => goodSide z.1 z.2) (5+r*(80+r*100)) := by
  apply Build.limit
  · unfold goodSide
    apply everyCode
    apply getD
    · apply mapO
      · scalar
      · unfold identity
        apply everyCode
        apply Build.isZero
        apply ksub
        · scalar
        · apply Build.cond
          · scalar
          · exact atom .kone
          · exact atom .kzero
    · exact atom .no
  · norm_num
    ring_nf; omega

def agreeCode : Build K (fun z : Fast.Labels r n => agree z.1 z.2)
    (5+n*(160+r*1000)) := by
  apply Build.limit
  · unfold agree
    apply everyCode
    apply Build.cond
    · apply Build.empty; apply locateCode <;> scalar
    · apply Build.empty; apply locateCode <;> scalar
    · apply Build.cond
      · apply Build.empty; apply locateCode <;> scalar
      · exact atom .no
      · exact atom .yes
  · norm_num
    ring_nf; omega

def sumCode : Build K (@Layer.score r) (4+r*40) := by
  apply Build.limit
  · apply Build.equal (f := fun x : Wt r => sumRange x)
    · unfold sumRange; apply Build.fold <;> scalar
    · intro x; exact sumRange_eq _
  · omega

def pricesCode : Build K (fun z : Prices r => value z.1 z.2) (20+r*80) := by
  apply Build.limit
  · exact radd ((atom .fst).seq sumCode) ((atom .snd).seq sumCode)
  · omega

abbrev View (K : Type) (r n : ℕ) := Pair K r n × Wt n × ℝ × Prices r
def pretestCode : Build K (fun z : View K r n => pretest z.1 z.2.1 z.2.2.1 z.2.2.2)
    (300+r*(400+r*200)+n*(600+r*1400)) := by
  apply Build.limit
  · unfold pretest
    apply Reduce.both
    · apply Reduce.both
      · apply Reduce.both
        · exact Reduce.both ((atom .fst).proj₁.seq goodCode) ((atom .fst).proj₂.seq goodCode)
        · exact (pair (atom .fst).proj₁.proj₂ (atom .fst).proj₂.proj₂).seq agreeCode
      · apply checkAt
        · scalar
        · apply table; unfold discounted; scalar
        · scalar
    · exact rle ((atom .snd).proj₂.proj₂.seq pricesCode)
        ((pair (atom .fst).proj₁.proj₂ (atom .snd).proj₁).seq totalCode)
  · repeat rw [max_eq_left (by omega)]
    ring_nf; omega

abbrev Query (K : Type) (r n : ℕ) := Input K r n × ℝ × Witness r n
def charge (n r m c : ℕ) := 500+r*(500+r*400)+n*(600+r*1400)+2*m+2*c

def acceptsCode (P : MM.Product K r n r c) :
    Build K (fun z : Query K r n =>
      accepts E z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2) (charge n r m c) := by
  apply Build.limit
  · apply Build.seq (q := pretestCode)
      (f := fun z : Query K r n =>
        (refresh E z.1.1 z.1.2.1 z.2.2.1,z.1.2.2,z.2.1,z.2.2.2))
    apply pair
    · exact pair
        ((pair (atom .fst).proj₁ (atom .snd).proj₂.proj₁.proj₁).seq (Fast.refreshCode E P))
        ((pair (atom .fst).proj₂.proj₁ (atom .snd).proj₂.proj₁.proj₂).seq (Fast.refreshCode E P))
    · scalar
  · unfold charge; ring_nf; omega

end WLMI.Offer
end

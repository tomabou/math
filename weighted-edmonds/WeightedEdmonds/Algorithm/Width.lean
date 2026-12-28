import WeightedEdmonds.Algorithm.Binary
import WeightedEdmonds.Algorithm.Probe
import WeightedEdmonds.Search.Access

/-
Removing any fixed lower bound on the number of augmented labels.
The costed solver on wide pencils yields one on arbitrary pencils,
including order zero and empty coefficient families.
-/

noncomputable section
namespace UCost.RCost
open WScaling WScaling.Polynomial

variable {S : Spec} {X : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {n m : X → ℕ} {a d : ℕ}

def WideResolver (S : Spec) [Work S] (d a : ℕ) : Prop :=
  ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {n m h B : X → ℕ}
    (C : (x : X) → Square (m x) (S.k (χ x))) (A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x)))
    (w : (x : X) → Weight (n x)),
    (∀ x, a < n x + m x * m x) → N E n → N E m → N E h → Mat E C →
    (∀ {Y : Type} {σ : Y → X} {U : Env S (χ ∘ σ)}, From E σ U →
      ∀ i : (y : Y) → Fin (n (σ y)), N U (fun y => (i y).val) →
        Mat U (fun y => A (σ y) (i y))) →
    (∀ x i, (A x i).rank ≤ d) → (∀ x, narrow (h x) (w x)) → Access E w →
    Bits E B →
    (∀ x i j, hgt (S.H (χ x)) (C x i j) ≤ B x) →
    (∀ x i a b, hgt (S.H (χ x)) (A x i a b) ≤ B x) →
    ∃ z : X → Option ℤ, P E (fun x => output (S.K (χ x)) (z x)) ∧
      ∀ x, Degree (weightedPencil (C x) (A x) (w x)).det (z x)

namespace Padding
export _root_.RCost.Padding (pad rank narrow degree)

omit [Work S] in
theorem access (b : ℕ) (hn : N E n) {w : (x : X) → Weight (n x)} (hw : Access E w) :
    Access E (fun x => pad b (w x)) := by
  intro Y σ D e i hi
  apply I.split (hi.lt (hn.comp e))
  · intro Z τ U g h
    have hu := hw (e.trans g) (fun z => ⟨_,h z⟩) (hi.comp g)
    exact hu.congr fun z => by simp only [pad,dif_pos (h z)]
  · intro Z τ U g h
    exact (I.const 0).congr fun z => by simp only [pad,dif_neg (h z)]

theorem matrices (b : ℕ) (hn : N E n)
    {A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x))}
    (ha : ∀ {Y : Type} {σ : Y → X} {U : Env S (χ ∘ σ)}, From E σ U →
      ∀ i : (y : Y) → Fin (n (σ y)), N U (fun y => (i y).val) →
        Mat U (fun y => A (σ y) (i y)))
    {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)} (e : From E σ D)
    (i : (y : Y) → Fin (n (σ y)+b)) (hi : N D (fun y => (i y).val)) :
    Mat D (fun y => pad b (A (σ y)) (i y)) := by
  intro Z τ U g j l hj hl
  apply F.split ((hi.comp g).lt (hn.comp (e.trans g)))
  · intro W υ V f h
    have hu := ha (e.trans (g.trans f)) (fun w => ⟨_,h w⟩) (hi.comp (g.trans f))
      (.refl V) (fun w => j (υ w)) (fun w => l (υ w)) (hj.comp f) (hl.comp f)
    exact hu.congr fun w => by simp only [pad,dif_pos (h w)]
  · intro W υ V f h
    exact F.zero.congr fun w => by simp [pad,h w]

end Padding

theorem WideResolver.resolve (r : WideResolver S d a) : Resolver S d := by
  intro X χ E n m h B C A w hn hm hh hc ha hr hw hwa hb hC hA
  let b := a+1
  have hsize (x : X) : a < n x+b + m x*m x := by unfold b; omega
  have hA' (x : X) (i : Fin (n x+b)) (j l : Fin (m x)) :
      hgt (S.H (χ x)) (Padding.pad b (A x) i j l) ≤ max (B x) 2 := by
    unfold Padding.pad
    split
    · exact (hA x _ j l).trans (le_max_left ..)
    · exact (hgt_zero (S.H (χ x)) (S.k (χ x))).trans (le_max_right ..)
  obtain ⟨z,hp,hz⟩ := r C (fun x => Padding.pad b (A x)) (fun x => Padding.pad b (w x))
    hsize (hn.add (.const b)) hm hh hc
    (fun e i hi => Padding.matrices b hn ha e i hi)
    (fun x => Padding.rank b (hr x)) (fun x => Padding.narrow b (hw x))
    (Padding.access b hn hwa) (hb.max (.const 2))
    (fun x i j => (hC x i j).trans (le_max_left ..)) hA'
  exact ⟨z,hp,fun x => (Padding.degree b (C x) (A x) (w x) _).mp (hz x)⟩

end UCost.RCost

end

/-
Reading arbitrary signed slices from the old numerical oracle, and
interpolating one corrected variable at fixed bounded degree d.
-/

noncomputable section
namespace UFast
open UCost WScaling WScaling.Interface WScaling.Polynomial MvPolynomial
open scoped Classical

variable {S : Spec} {X : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {d : ℕ} {n : X → ℕ} {b : (x : X) → Fin (n x) → S.k (χ x)}
    {g : (x : X) → Poly (n x) (S.k (χ x))} {p : (x : X) → Weight (n x)}
    {s : (x : X) → State (n x) (S.k (χ x))}
    {i : (x : X) → Fin (n x)} {e j : X → ℤ}

export Fast (baseNodes)

theorem basePowers (d : ℕ) :
    Mat E (fun x => powers (baseNodes (S.H (χ x)) (S.k (χ x)) d)) := by
  intro Y σ D _ i j hi hj
  exact (F.grid hi).pow hj

theorem baseWeight (u v : Fin (d+1)) :
    F E (fun x => (powers (baseNodes (S.H (χ x)) (S.k (χ x)) d))⁻¹ u v) :=
  Mat.inv (basePowers (E := E) d) (.const _) (.refl E) (fun _ => u) (fun _ => v)
    (.const _) (.const _)

theorem scale_cost {a : (x : X) → S.k (χ x)} (hb : UCost.RCost.Center E b)
    (hi : N E (fun x => (i x).val)) (ha : F E a) :
    UCost.RCost.Center E (fun x => scaleAt (b x) (i x) (a x)) := by
  intro Y σ D h u hu
  have he : B D (fun y => i (σ y) = u y) :=
    ((hi.comp h).eq hu).congr fun _ => Fin.ext_iff.symm
  exact (F.branch he (ha.comp h) F.one).mul (hb h u hu)

omit [Work S] in
theorem cost_offset (d : ℕ) (he : I E e) : I E (fun x => offset d (e x)) :=
  I.branch (he.lt (.const 0)) (.const _) (.const _)

omit [Work S] in
theorem cost_jump (d a : ℕ) (he : I E e) : I E (fun x => jump d (e x) a) :=
  (cost_offset d he).add (he.mul (.const _))

theorem Bundle.signed (h : Bundle E g p s) (hs : ∀ x, Valid (terms (g x)) (p x) (s x))
    (hb : UCost.RCost.Center E b) (hj : I E j) (hu : ∀ x, j x < (s x).prec) :
    F E (fun x => MvPolynomial.eval (b x) (normalized (p x) (s x).mu (g x) (j x))) := by
  apply F.split ((I.const 0).le hj)
  · intro Y σ D q hl
    have hm (y : Y) : (j (σ y)).toNat < (s (σ y)).prec.toNat := by
      have := hu (σ y)
      have := hl y
      omega
    have hn := (hj.comp q).toNat ((h.prec.comp q).small.mono fun y => (hm y).le)
    exact (h.eval q (fun y => b (σ y)) (hb.comp q) (fun y => ⟨_,hm y⟩) hn).congr fun y => by
      simp only [current,window,Int.toNat_of_nonneg (hl y)]
  · intro Y σ D q hl
    exact F.zero.congr fun y => by
      rw [(valid_order (hs (σ y))).1 _ (lt_of_not_ge (hl y)),map_zero]

theorem Bundle.shifted (h : Bundle E g p s)
    (hd : ∀ x i, degreeOf i (g x) ≤ d) (hs : ∀ x, Valid (terms (g x)) (p x) (s x))
    (hi : N E (fun x => (i x).val)) (he : I E e)
    (hr : ∀ x, -1 ≤ e x ∧ e x ≤ 1)
    (hb : UCost.RCost.Center E b) (hj : I E j) (hu : ∀ x, j x < (s x).prec) :
    F E (fun x => MvPolynomial.eval (b x) (intermediate (g x) (p x) (s x) d (i x) (e x) (j x))) := by
  let z (x : X) := baseNodes (S.H (χ x)) (S.k (χ x)) d
  simp only [fun x => intermediate_mask (z x) (i x) (hd x) (p x) (s x) (e x) (j x),
    map_sum,mask_eval,sampleMask]
  apply F.sum_const
  intro u
  apply F.sum_const
  intro v
  apply (baseWeight u v).mul
  apply h.signed hs (scale_cost hb hi (F.grid (.const _))) (hj.sub (cost_jump d u.val he))
  intro x
  have h0 := (jump_bounds (x := u.val) (d := (d:ℤ)) (by omega) (hr x)).1
  exact (sub_le_self _ h0).trans_lt (hu x)

end UFast

end

/-
The correction loss is the first degree whose slice is visible at
one of the supplied samples. No polynomial identity oracle is called.
-/

noncomputable section
namespace UFast
open UCost WScaling WScaling.Interface WScaling.Polynomial MvPolynomial

export Fast (seen first_loss)

variable {d : ℕ}
variable {S : Spec} {X : Type} {χ : X → S.I} [Work S] {E : Env S χ} {n m : X → ℕ}
    {g : (x : X) → Poly (n x) (S.k (χ x))} {p : (x : X) → Weight (n x)} {s : (x : X) → State (n x) (S.k (χ x))}
    {i : (x : X) → Fin (n x)} {e : X → ℤ}

theorem cost_loss (hd : ∀ x i, degreeOf i (g x) ≤ d) (hs : ∀ x, Valid (terms (g x)) (p x) (s x))
    (h : Bundle E g p s) (hi : N E (fun x => (i x).val)) (he : I E e)
    (hl : ∀ x, Legal d (s x) (.digit (i x) (e x)))
    (L : (x : X) → Fin (m x) → Fin (n x) → S.k (χ x)) (hm : N E m)
    (hL : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ j : (y : Y) → Fin (m (σ y)), N D (fun y => (j y).val) →
        UCost.RCost.Center D (fun y => L (σ y) (j y)))
    (hit : ∀ x, ∃ j, eval (L x j)
      (normalized (change (p x) (i x) (e x)) (step d (i x) (e x) (s x)).mu (g x) 0) ≠ 0) :
    I E (fun x => loss d (i x) (e x) (s x)) := by
  let v x := seen (g x) (p x) (s x) d (i x) (e x) (L x)
  have hcost : N E (fun x => first (d+1) (v x)) := by
    apply N.first (.const _)
    intro Y σ D u a ha
    apply B.ex (hm.comp u)
    intro Z τ U f j hj
    have r := u.trans f
    have hA (z : Z) : (a (τ z)).val < (s (σ (τ z))).prec := by
      have hb := (hl (σ (τ z))).2.2.1
      have hc := (a (τ z)).isLt
      omega
    exact ((h.comp r).shifted (fun z => hd _) (fun z => hs _)
      (hi.comp r) (he.comp r) (fun _ => ⟨(hl _).1,(hl _).2.1⟩)
      (b := fun z => L (σ (τ z)) (j z)) (hL r j hj) (ha.comp f).cast hA).ne F.zero
  exact hcost.cast.congr fun x => first_loss (hd x) (hs x) (hl x) (hit x)

end UFast

end

/-
Numerical bundle transitions. The charged loss search and the charged
point evaluators share the same old bundle. Their inputs do not include
the formal minimum, support or weight table at the next digit.
-/

noncomputable section
namespace UFast
open UCost WScaling WScaling.Interface WScaling.Polynomial MvPolynomial

variable {S : Spec} {X : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {d : ℕ} {n : X → ℕ}
    {g : (x : X) → Poly (n x) (S.k (χ x))} {p : (x : X) → Weight (n x)}
    {s : (x : X) → State (n x) (S.k (χ x))}

omit [Work S] in
theorem cost_seed (hn : N E n) (d : ℕ) :
    N E (fun x => (budget (n x) d).toNat) := by
  refine ((hn.mul (.const d)).add (.const 1)).congr fun x => ?_
  rw [← seed_eq]
  exact (Int.toNat_natCast _).symm

theorem cut_bundle (hn : N E n) (h : Bundle E g p s)
    (hl : ∀ x, Legal d (s x) .cut) :
    Bundle E g p (fun x => trim (budget (n x) d) (s x)) := by
  refine ⟨h.mu,cost_seed hn d,?_⟩
  intro Y σ D f b hb j hj
  have hu (y : Y) : (j y).val < (s (σ y)).prec.toNat :=
    (j y).isLt.trans_le (Int.toNat_le_toNat (hl (σ y)).1)
  exact h.eval f b hb (fun y => ⟨_,hu y⟩) hj

theorem digit_bundle (_hn : N E n) (hd : ∀ x i, degreeOf i (g x) ≤ d)
    (hs : ∀ x, Valid (terms (g x)) (p x) (s x)) (h : Bundle E g p s)
    (i : (x : X) → Fin (n x)) (e : X → ℤ) (hi : N E (fun x => (i x).val)) (he : I E e)
    (hl : ∀ x, Legal d (s x) (.digit (i x) (e x)))
    {m : X → ℕ} (L : (x : X) → Fin (m x) → Fin (n x) → S.k (χ x)) (hm : N E m)
    (hL : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ j : (y : Y) → Fin (m (σ y)), N D (fun y => (j y).val) →
        UCost.RCost.Center D (fun y => L (σ y) (j y)))
    (hit : ∀ x, ∃ j, eval (L x j)
      (normalized (change (p x) (i x) (e x)) (step d (i x) (e x) (s x)).mu (g x) 0) ≠ 0) :
    Bundle E g (fun x => change (p x) (i x) (e x))
      (fun x => step d (i x) (e x) (s x)) := by
  have ha := cost_loss hd hs h hi he hl L hm hL hit
  have hb (x : X) := loss_bounds (i x) (hs x) (terms_bounded (hd x))
    ⟨(hl x).1,(hl x).2.1⟩ (hl x).2.2.1
  refine ⟨(h.mu.sub (cost_offset d he)).add ha,?_,?_⟩
  · have hd' := ha.toNat ((Small.const d).mono (fun x => by have := hb x; omega))
    exact (h.prec.sub hd').congr fun x => by
      have := hb x
      simp only [step]
      omega
  · intro Y σ D f b hb' j hj
    have hw (y : Y) :
        loss d (i (σ y)) (e (σ y)) (s (σ y)) + (j y).val < (s (σ y)).prec := by
      have := (j y).isLt
      simp only [step] at this
      omega
    have hc := (h.comp f).shifted (fun _ => hd _) (fun _ => hs _)
      (hi.comp f) (he.comp f) (fun _ => ⟨(hl _).1,(hl _).2.1⟩)
      (b := b) hb' ((ha.comp f).add hj.cast) hw
    exact hc.congr fun y => by simp only [current,window,corrected_eq]

end UFast

end

/-
Costed initial and doubled evaluation bundles. The determinant
subroutine is the same charged elimination as the initial-center search.
-/

noncomputable section
namespace UFast
open UCost WScaling WScaling.Interface WScaling.Polynomial MvPolynomial

variable {S : Spec} {X : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {d : ℕ} {n m : X → ℕ}
    {g : (x : X) → Poly (n x) (S.k (χ x))} {p : (x : X) → Weight (n x)}
    {s : (x : X) → State (n x) (S.k (χ x))}

theorem start_bundle (d : ℕ) (hn : N E n) (hg : Local.Reads E g) :
    Bundle E g (fun _ _ => 0)
      (fun x => initial (budget (n x) d) (terms (g x))) := by
  refine ⟨I.const 0,cost_seed hn d,?_⟩
  intro Y σ D h b hb j hj
  have ha := hg.read h b hb
  apply (F.branch (hj.eq (.const 0)) ha F.zero).congr
  intro y
  exact startSamples_eq _ (fun v => eval v (g (σ y))) (fun _ => rfl) _ _

theorem init_bundle (d : ℕ) (hn : N E n) (hm : N E m)
    {C : (x : X) → Square (m x) (S.k (χ x))} {A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x))}
    (hC : Mat E C) (hA : Local.Coefficients E A) :
    Bundle E (fun x => (pencil (C x) (augment (A x))).det) (fun _ _ => 0)
      (fun x => initial (budget (n x + m x * m x) d)
        (terms (pencil (C x) (augment (A x))).det)) :=
  start_bundle d (hn.add (hm.mul hm))
    (Local.pencilRead (hn.add (hm.mul hm)) hm hC (hA.aug hn hm))

end UFast

end

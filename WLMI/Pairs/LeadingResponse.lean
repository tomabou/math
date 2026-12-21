import WLMI.Pairs.Bonds
import WLMI.Fallback.SolverCost
import WLMI.Pairs.OfferCost

/-! # A transversal is a common basis with a partition matroid -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix
variable {K : Type} [Field K] {n : ℕ} {A : Rep K (Fin n)}
  {a b : Choice (Fin n)} {S : Pair K n (n+n)}
  {s : Finset (Fin (n+n))} {e g : Color (Fin n)}

def tag (e : Color (Fin n)) : Fin (n+n) :=
  finSumFinEquiv (if e.2 then (Sum.inr e.1) else Sum.inl e.1)

def untag (j : Fin (n+n)) : Color (Fin n) :=
  Sum.elim (fun i => (i,false)) (fun i => (i,true)) (finSumFinEquiv.symm j)

@[simp] theorem read_tag (e : Color (Fin n)) : untag (tag e) = e := by
  obtain ⟨i,b⟩ := e
  cases b <;> simp only [tag,untag,Equiv.symm_apply_apply] <;> rfl

@[simp] theorem tag_read (i : Fin (n+n)) : tag (untag i) = i := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp only [untag,tag,Equiv.symm_apply_apply] <;> rfl

def front (A : Rep K (Fin n)) : Tab K n (n+n) :=
  fun i j => A i (untag j)

def partition (K : Type) [Field K] (n : ℕ) : Tab K n (n+n) :=
  fun i j => if i = (untag j).1 then 1 else 0

def colored (w : Wt n) : Wt (n+n) := fun j => red w (untag j)
def select (f : Tuple (Fin n)) : Finset (Fin (n+n)) := univ.image (tag ∘ f)

theorem enumerate {f : Tuple (Fin n)} (hf : Injective f) :
    ∃ σ : Fin n ≃ select f, ∀ i, (σ i).val = tag (f i) := by
  let g : Fin n → select f := fun i => ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hg : Bijective g := by
    constructor
    · intro i j hij
      have he : tag (f i) = tag (f j) := congrArg Subtype.val hij
      apply hf
      simpa using congrArg untag he
    · intro i
      obtain ⟨j,_,hj⟩ := mem_image.mp i.property
      exact ⟨j,Subtype.ext hj⟩
  exact ⟨Equiv.ofBijective g hg,fun _ => rfl⟩

theorem indep_iff {f : Tuple (Fin n)} (hf : Injective f) :
    Indep (front A) (select f) ↔ law A f := by
  obtain ⟨σ,hσ⟩ := enumerate hf
  rw [← det_iff σ,law,num]
  have he : Matrix.of (fun i j => front A i (σ j).val) = cols A f := by
    ext i j
    simp [front,hσ]
  rw [he]

theorem inject_pick (a : Choice (Fin n)) : Injective (pick a) :=
  fun _ _ h => congrArg Prod.fst h

theorem cost_eq (w : Wt n) (a : Choice (Fin n)) :
    wt (colored w) (select (pick a)) = gainR w a := by
  obtain ⟨σ,hσ⟩ := enumerate (inject_pick a)
  rw [wt,← sum_attach _ (colored w),← univ_eq_attach,← Equiv.sum_comp σ]
  simp [gainR,gain,colored,hσ]

theorem basis_of_law (h : law A (pick a)) :
    Basis (front A) (partition K n) (select (pick a)) := by
  obtain ⟨σ,hσ⟩ := enumerate (inject_pick a)
  have hh : Matrix.of (fun i j => partition K n i (σ j).val) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    simp [partition,hσ,pick,Matrix.one_apply]
  exact ⟨σ,mul_ne_zero ((det_iff σ).mpr ((indep_iff (inject_pick a)).mpr h))
    (by rw [hh,det_one]; exact one_ne_zero)⟩

theorem partitioned (h : Basis (front A) (partition K n) s) :
    ∃ a, select (pick a) = s ∧ law A (pick a) := by
  obtain ⟨⟨ha,hb⟩,hn⟩ := basis_iff.mp h
  obtain ⟨f,hf,hf'⟩ := hb.support
  let σ : s ≃ Fin n := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simp [hn]⟩)
  let a := fun i => (untag (σ.symm i).val).2
  have he (i) : tag (pick a i) = (σ.symm i).val := by
    have hh : partition K n i (σ.symm i).val ≠ 0 := by
      have hg : partition K n (σ (σ.symm i)) (σ.symm i).val ≠ 0 := hf' _
      simpa using hg
    have hx : i = (untag (σ.symm i).val).1 := by
      by_contra hx; simp [partition,hx] at hh
    exact (congrArg tag (Prod.ext hx (show (pick a i).2 = _ from rfl) :
      pick a i = untag (σ.symm i).val)).trans (tag_read _)
  have hs : select (pick a) = s := by
    ext e
    simp only [select,mem_image,mem_univ,true_and,Function.comp_apply,he]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ (σ.symm i).property,fun h => ⟨σ ⟨e,h⟩,by simp⟩⟩
  exact ⟨a,hs,(indep_iff (inject_pick a)).mp (hs.symm ▸ ha)⟩

theorem partition_copy (h : Represents (partition K n) S.2.1)
    (he : e.1 = g.1) (i : Fin n) :
    S.2.1 i (tag e) = S.2.1 i (tag g) := by
  let f := fun b : Bool => if b then tag e else tag g
  let c := fun b : Bool => if b then (1:K) else -1
  have hh : ∀ i, ∑ b, c b * partition K n i (f b) = 0 := by
    intro j; by_cases ha : j = g.1 <;> simp [f,c,partition,he,ha]
  have ht := (h Bool f c).mp hh i
  simpa [f,c,Fintype.sum_bool,← sub_eq_add_neg,sub_eq_zero] using ht

end WLMI.Flag
end

/-! # Recovering colors and the corresponding row-price permutation -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix
variable {K : Type} [Field K] {n : ℕ} {A : Rep K (Fin n)}
  {a b : Choice (Fin n)} {S : Pair K n (n+n)}
  {s : Finset (Fin (n+n))} {e g : Color (Fin n)}

abbrev Slots (n : ℕ) := Lab n (n+n)

def decode (b : Slots n) (i : Fin n) :=
  if locate b (tag (i,true)) = none then false else true

def site (b : Slots n) (i : Fin n) :=
  (locate b (tag (pick (decode b) i))).getD i

theorem tagged {a : Choice (Fin n)} {i : Fin n} {c : Bool} :
    tag (i,c) ∈ select (pick a) ↔ a i = c := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    have hh : (j,a j) = (i,c) := by simpa [pick] using congrArg untag hj
    cases hh; rfl
  · rintro rfl
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem decode_ok {D : Tab K n (n+n)} {b : Slots n} (h : Basic D b)
    (hs : select (pick a) = picked b) : decode b = a := by
  funext i
  cases hi : a i with
  | false =>
    have hn : locate b (tag (i,true)) = none := by
      unfold locate
      cases hh : scan _ with
      | none => rfl
      | some u =>
        obtain ⟨j,hj⟩ := scan_mem hh
        split at hj
        · rename_i he
          have : tag (i,true) ∈ select (pick a) := hs.symm ▸ mem_picked.mpr ⟨j,he⟩
          simp [tagged,hi] at this
        · contradiction
    simp [decode,hn]
  | true =>
    have hm : tag (i,true) ∈ picked b := hs ▸ tagged.mpr hi
    obtain ⟨j,hj⟩ := mem_picked.mp hm
    simp [decode,locate_ok h hj]

structure Packed (A : Rep K (Fin n)) (S : Pair K n (n+n)) : Prop where
  valid : Valid (front A) (partition K n) S
  full : (picked S.1.2).card = n

theorem Packed.basis (h : Packed A S) :
    select (pick (decode S.2.2)) = picked S.1.2 ∧ law A (pick (decode S.2.2)) := by
  obtain ⟨a,ha,hb⟩ := partitioned (basis_iff.mpr ⟨h.valid.common,h.full⟩)
  rw [decode_ok h.valid.bb (ha.trans h.valid.same)]
  exact ⟨ha,hb⟩

theorem Packed.at_site (h : Packed A S) (i : Fin n) :
    S.2.2 (site S.2.2 i) = some (tag (pick (decode S.2.2) i)) := by
  have hi : tag (pick (decode S.2.2) i) ∈ picked S.2.2 := by
    rw [← h.valid.same,← h.basis.1]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨j,hj⟩ := mem_picked.mp hi
  unfold site
  rw [locate_ok h.valid.bb hj]
  exact hj

theorem Packed.bij (h : Packed A S) : Bijective (site S.2.2) := by
  apply Finite.injective_iff_bijective.mp
  intro i j he
  have hi := h.at_site i
  rw [he,h.at_site j] at hi
  have hh := congrArg untag (Option.some.inj hi)
  simp only [read_tag] at hh
  exact (inject_pick _ hh).symm

theorem Packed.target (h : Packed A S) (e : Color (Fin n)) :
    S.2.1 (site S.2.2 e.1) (tag e) ≠ 0 := by
  rw [partition_copy (S:=S) (e:=e) h.valid.right (g:=pick (decode S.2.2) e.1) rfl]
  simp [h.valid.bb _ _ (h.at_site e.1)]

end WLMI.Flag
end

/-! # Price output of a paired subsolver -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {n : ℕ}
  {A : Rep K (Fin n)} {a b : Choice ι} {S : Pair K n (n+n)}
  {P : Rule ι} {u z : Paint ι} {w : ι → ℝ} {H E : ℝ}

structure Response (P : Rule ι) (w : ι → ℝ) (b : Choice ι) (z : Paint ι) (E : ℝ) : Prop where
  live : P (pick b)
  colors : diff z = w
  bounds : ∀ f, P f → gain z f ≤ gain z (pick b) + E

theorem Response.bound (h : Response P w b z E) (ha : Aim P w a H) {f} (hf : P f) :
    gain z f ≤ gain z (pick a) + (H+E) := by
  have hb := ha.best b h.live
  rw [← h.colors,along,along] at hb
  linarith [h.bounds _ hf]

theorem Response.fine (h : Response P w b z E) (ha : Aim P w a H) (i e)
    (he : Arc P a i e) : -(H+E) ≤ slack a z i e := by
  have hh := h.bound ha he
  rw [gain_change] at hh
  unfold slack
  linarith

def prices (w : Wt n) (y : Wt n) (b : Slots n) : Paint (Fin n) :=
  fun e => red w e - y (site b e.1)

theorem Packed.front_match (h : Packed A S) {f} (hf : law A f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, S.1.1 (σ i) (tag (f i)) ≠ 0 := by
  let D : Rep K (Fin n) := Matrix.of fun i e => S.1.1 i (tag e)
  have he : S.1.1 = front D := by funext i j; simp [D,front]
  have hp := (h.valid.left.same _).mp ((indep_iff (unique_law _ hf)).mpr hf)
  rw [he,indep_iff (unique_law _ hf)] at hp
  exact matching hp

theorem Packed.respond (h : Packed A S) {w x y : Wt n} {ρ : ℝ}
    (hc : ∀ i j e, WLMI.Arc S i j e → colored w e ≤ x i + y j + 2*ρ)
    (hb : (∑ i, x i) + ∑ j, y j ≤ gainR w (decode S.2.2) + n*ρ) :
    Response (law A) w (decode S.2.2) (prices w y S.2.2) (3*n*ρ) := by
  have he : diff (prices w y S.2.2) = w := by
    funext i; simp [diff,prices,red]
  refine ⟨h.basis.2,he,fun f hf => ?_⟩
  obtain ⟨σ,hσ⟩ := h.front_match hf
  have ht : gain (prices w y S.2.2) f ≤ (∑ i, x i) + n*(2*ρ) := by
    calc
      _ ≤ ∑ i, (x (σ i) + 2*ρ) := by
        apply sum_le_sum
        intro i _
        have hh := hc (σ i) (site S.2.2 (f i).1) (tag (f i)) ⟨hσ i,h.target _⟩
        rw [colored,read_tag] at hh
        rw [prices]
        linarith
      _ = _ := by simp only [sum_add_distrib,Equiv.sum_comp,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul]
  have hs : gain (prices w y S.2.2) (pick (decode S.2.2)) =
      gainR w (decode S.2.2) - ∑ i, y i := by
    have hj : ∑ i, y (site S.2.2 i) = ∑ i, y i :=
      Equiv.sum_comp (Equiv.ofBijective _ h.bij) y
    rw [← hj,gainR,gain,gain,← sum_sub_distrib]
    rfl
  linarith

end WLMI.Flag
end

/-! # Coarsening prices and recording ordered classes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Finset Function Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b : Choice ι}
  {P Q : Rule ι} {u p z : Paint ι} {w : ι → ℝ} {H E L : ℝ}

def groupHead (z : Paint ι) (L : ℝ) (e : Color ι) :=
  ∀ f, z f < z e → z f + L < z e

open scoped Classical in
def heads (z : Paint ι) (L : ℝ) (e : Color ι) :=
  univ.filter fun f => groupHead z L f ∧ z f ≤ z e

@[simp] theorem head_mem {e f : Color ι} :
    f ∈ heads z L e ↔ groupHead z L f ∧ z f ≤ z e := by
  classical
  simp [heads]

def height (z : Paint ι) (L : ℝ) : Paint ι := fun e => ((heads z L e).card : ℝ)

def base (z : Paint ι) (L : ℝ) : Paint ι := fun e =>
  if h : (heads z L e).Nonempty then ((heads z L e).image z).max' (h.image _) else 0

def under (z : Paint ι) (e : Color ι) := (univ.filter fun i => z i < z e).card

theorem under_le (z : Paint ι) (e : Color ι) : under z e ≤ Fintype.card (Color ι) :=
  card_le_univ _

theorem under_mono {e f} (h : z e < z f) : under z e < under z f := by
  apply card_lt_card
  refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans h⟩,?_⟩
  intro hh
  exact lt_irrefl _ (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ _,h⟩))).2

theorem close_head (h : 0 ≤ L) (e : Color ι) :
    ∃ f ∈ heads z L e, z e ≤ z f + under z e * L := by
  induction he : under z e using Nat.strong_induction_on generalizing e with
  | h n ih =>
    by_cases hh : groupHead z L e
    · exact ⟨e,head_mem.mpr ⟨hh,le_rfl⟩,le_add_of_nonneg_right (by positivity)⟩
    unfold groupHead at hh
    push Not at hh
    obtain ⟨f,hf,hl⟩ := hh
    have hu := under_mono hf
    rw [he] at hu
    obtain ⟨g,hg,ht⟩ := ih _ hu f rfl
    have h' : (under z f : ℝ)+1 ≤ n := by exact_mod_cast hu
    exact ⟨g,head_mem.mpr ⟨(head_mem.mp hg).1,(head_mem.mp hg).2.trans hf.le⟩,
      by linarith [mul_le_mul_of_nonneg_right h' h]⟩

theorem height_sub {e f} (h : z e ≤ z f + L) : heads z L e ⊆ heads z L f := by
  intro k hk
  obtain ⟨ht,he⟩ := head_mem.mp hk
  exact head_mem.mpr ⟨ht,le_of_not_gt (fun hl => (ht _ hl).not_ge (he.trans h))⟩

theorem height_ok (z : Paint ι) (h : 0 ≤ L) :
    UnitSteps (height z L) (Fintype.card (Color ι)) := by
  refine ⟨⟨fun e => by unfold height; positivity,?_,?_⟩,?_⟩
  · intro e
    exact Nat.cast_le.mpr (card_le_univ _)
  · intro e f he
    unfold height at *
    exact_mod_cast (Nat.cast_lt (α:=ℝ)).mp he
  · intro e
    obtain ⟨g,hg,_⟩ := close_head (z:=z) h e
    unfold height
    exact_mod_cast (card_pos.mpr ⟨_,hg⟩ : 0 < (heads z L e).card)

theorem base_flat (h : 0 ≤ L) (z : Paint ι) : Flat (height z L) (base z L) := by
  intro i j he
  have hm : (heads z L i).card = (heads z L j).card := Nat.cast_injective (R:=ℝ) he
  have hh : heads z L i = heads z L j := by
    rcases le_total (z i) (z j) with hi|hj
    · exact eq_of_subset_of_card_le (height_sub (by linarith)) hm.ge
    · exact (eq_of_subset_of_card_le (height_sub (by linarith)) hm.le).symm
  simp only [base,hh]

theorem base_bound (z : Paint ι) (h : 0 ≤ L) (e : Color ι) :
    base z L e ≤ z e ∧ z e ≤ base z L e + Fintype.card (Color ι)*L := by
  obtain ⟨g,hg,he⟩ := close_head (z:=z) h e
  have hn : (heads z L e).Nonempty := ⟨g,hg⟩
  rw [base,dite_eq_left hn]
  constructor
  · apply max'_le
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact (head_mem.mp hj).2
  · exact he.trans (add_le_add (le_max' _ _ (mem_image.mpr ⟨g,hg,rfl⟩))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (under_le _ _)) h))

theorem base_error (z : Paint ι) (h : 0 ≤ L) (i : ι) :
    |diff z i - diff (base z L) i| ≤ Fintype.card (Color ι) * L := by
  have h₀ := base_bound z h (i,false)
  have h₁ := base_bound z h (i,true)
  unfold diff
  rw [abs_le]; constructor <;> linarith

theorem height_mono {e f} (h : z e ≤ z f + L) : height z L e ≤ height z L f :=
  Nat.cast_le.mpr (card_le_card (height_sub h))

theorem Response.dom (h : Response P w b z E) (ha : Aim P w a H) (hb : H+E ≤ L) :
    Dom P (pick a) (height z L) := by
  intro i e he
  have ht := h.fine ha i e he
  unfold slack at ht
  exact height_mono (by linarith)

def bestFace (P : Rule ι) (p : Paint ι) (f : Tuple ι) : Rule ι :=
  fun g => P g ∧ gain p g = gain p f

theorem terrace (h : Response P w b z E) (ha : Aim P w a H)
    (hs : Exchange P) (hn : 0 ≤ H) (hb : H+E ≤ L) :
    let q := height z L
    let R := bestFace P q (pick b)
    Filter P R q ∧ R (pick a) ∧ R (pick b) ∧ Bonds P R a z (H+E) L := by
  have hb' : Dom P (pick b) (height z L) := by
    intro i e he
    have ht := h.bounds _ he
    rw [gain_change] at ht
    exact height_mono (by linarith)
  let q := height z L
  let R := bestFace P q (pick b)
  have hf : Filter P R q :=
    ⟨fun _ hh => hh.1,fun _ _ hg hk => (hs.opt h.live hb' hk).trans_eq hg.2.symm,
      fun _ _ hg hk he => ⟨hk,he.trans hg.2⟩⟩
  have ha' : R (pick a) := ⟨ha.live,le_antisymm (hs.opt h.live hb' ha.live)
    (hs.opt ha.live (h.dom ha hb) h.live)⟩
  refine ⟨hf,ha',⟨h.live,rfl⟩,h.fine ha,?_⟩
  intro i e he hh
  have hn' : ¬ q (pick a i) ≤ q e := fun ht =>
    hh ((hf.arc ha' i e).mpr ⟨he,le_antisymm (hf.dom ha' i e he) ht⟩)
  have h' : ¬ z (pick a i) ≤ z e + L := fun h => hn' (height_mono h)
  unfold slack; linarith

end WLMI.Flag
end

/-!
# Using the leading-digit solver with an exact color difference

The right-hand price for a pair is subtracted from both of its original
real weights. Thus truncation changes the slack bound but not the objective.
-/
noncomputable section
namespace WLMI.Flag
open Finset Layer
variable {K : Type} [Field K] {n m k : ℕ} {A : Rep K (Fin n)}
  {w : Wt n} {ρ : ℝ} {Y : Stage K n (n+n)}

theorem precision {u : Wt m} {t : Prices m} (h : Rounded (2^k*ρ) u k t) (i : Fin m) :
    ρ * t.1 i - ρ ≤ u i ∧ u i ≤ ρ * t.1 i + ρ := by
  have hp : (0:ℝ) < 2^k := by positivity
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith [h.lo i,h.hi i,h.eq i]

def finalPair (w : Wt n) (ρ : ℝ) (Y : Stage K n (n+n)) :=
  (decode Y.2.2.tab.2.2,prices w (fun i => ρ*Y.2.2.Y i) Y.2.2.tab.2.2)

theorem response (h : StageOK (front A) (partition K n) (colored w) (2^k*ρ) k Y)
    (hr : 0 ≤ ρ) :
    Response (law A) w (finalPair w ρ Y).1 (finalPair w ρ Y).2 (3*n*ρ) := by
  let S := Y.2.2.tab
  have hc := Offer.credible h.ordered h.full
  have ha : Packed A S := ⟨hc.valid,hc.size⟩
  refine ha.respond (w:=w) (ρ:=ρ) (x:=fun i => ρ*Y.2.2.X i) (y:=fun i => ρ*Y.2.2.Y i) ?_ ?_
  · intro i j e he
    have hb : Y.2.1.1 e - 1 ≤ Y.2.2.X i + Y.2.2.Y j := hc.bound i j e he
    linarith [(precision h.coeff e).2,mul_le_mul_of_nonneg_left hb hr]
  · have hb : (∑ i, Y.2.2.X i) + (∑ j, Y.2.2.Y j) ≤ wt Y.2.1.1 (picked S.1.2) :=
      hc.equal
    have ht := sum_le_sum (s:=picked S.1.2) fun e _ => (precision h.coeff e).1
    have hs : (picked S.1.2).card = n := ha.full
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,hs] at ht
    rw [← cost_eq,ha.basis.1,← mul_sum,← mul_sum]
    unfold wt at *
    linarith [mul_le_mul_of_nonneg_left hb hr]

theorem within_colored (h : Within (2^k*ρ) w) (hr : 0 ≤ ρ) :
    Within (2^k*ρ) (colored w) := by
  intro i
  unfold colored red
  split
  · exact h _
  · exact ⟨neg_nonpos.mpr (by positivity),by positivity⟩

end WLMI.Flag
end

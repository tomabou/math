import WLMI.Scaling.LayerPhase
import WLMI.Distances.Refresh

/-! # Distances used in a single price adjustment -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Finset
variable {w : Wt n} {x' y' : Wt r} {δ : ℝ}

def gaps (w : Wt n) : Wt n := fun e => w e - 1

/-- An integral grid, independent of the characteristic of K. -/
def Whole (t : ℝ) := ∃ z : ℤ, t = z
def Grid {m : ℕ} (x : Wt m) := ∀ i, Whole (x i)

theorem whole_zero : Whole 0 := ⟨0,by simp⟩
theorem whole_one : Whole 1 := ⟨1,by simp⟩
theorem Whole.add {s t : ℝ} (h : Whole s) (g : Whole t) : Whole (s+t) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i+j,by simp⟩
theorem Whole.sub {s t : ℝ} (h : Whole s) (g : Whole t) : Whole (s-t) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i-j,by simp⟩
theorem Whole.step {s : ℝ} (h : Whole s) (hs : 0 < s) : 1 ≤ s := by
  obtain ⟨i,rfl⟩ := h
  have hi : 0 < i := by exact_mod_cast hs
  exact_mod_cast (show 1 ≤ i by omega)

structure Feasible (S : Pair K r n) (w : Wt n) (x y : Wt r) : Prop where
  bound : ∀ {i j e}, Arc S i j e → w e ≤ x i + y j + 1
  tight : ∀ {i j e}, Matched S i j e → w e = x i + y j

theorem Good.feasible (h : Good S x y a b c p q T) : Feasible S (weight p q) x y := by
  refine ⟨fun ha => h.bound ha,?_⟩
  intro i j e hm
  obtain ⟨hi,hj,_⟩ := h.pair hm
  rw [weight,hi,hj,add_assoc]

theorem Feasible.nonneg (h : Feasible S w x y) : NonnegSlack S (gaps w) (x,y) := by
  intro i j e ha
  have hb := h.bound ha
  apply Prod.Lex.lt_iff.mpr
  change 0 < x i + (y j - (w e - 1)) ∨
    0 = x i + (y j - (w e - 1)) ∧ (0:ℤ) < 0 + (0 - -1)
  rcases hb.lt_or_eq with he|he
  · left; linarith
  · right; constructor <;> linarith

def defect (S : Pair K r n) := r - (picked S.1.2).card

def value (x y : Wt r) := score x + score y

structure Shift (S : Pair K r n) (x y x' y' : Wt r) (δ : ℝ) : Prop where
  src : ∀ i, S.1.2 i = none → x' i = x i - δ
  dst : ∀ j, S.2.2 j = none → y' j = y j
  a : ∀ i, x i - δ ≤ x' i ∧ x' i ≤ x i
  b : ∀ j, y j ≤ y' j ∧ y' j ≤ y j + δ
  eq : ∀ {i j e}, Matched S i j e → x' i + y' j = x i + y j

theorem Shift.cost (h : Shift S x y x' y' δ) (hv : Valid D F S) :
    value x' y' = value x y - defect S * δ := by
  let s := picked S.1.2
  let f₁ : Wt r := fun i => x' i - x i + δ
  let f₂ : Wt r := fun j => y' j - y j
  have ha : FloorAt S.1.2 f₁ 0 :=
    ⟨fun i => by dsimp [f₁]; linarith [(h.a i).1],
      fun i hi => by dsimp [f₁]; rw [h.src _ hi]; ring⟩
  have hb : FloorAt S.2.2 f₂ 0 :=
    ⟨fun j => sub_nonneg.mpr (h.b j).1,
      fun j hj => by dsimp [f₂]; rw [h.dst _ hj,sub_self]⟩
  have h₁ : ∀ e : s, ∃ i, S.1.2 i = some e.val := fun e => mem_picked.mp e.property
  have h₂ : ∀ e : s, ∃ i, S.2.2 i = some e.val :=
    fun e => mem_picked.mp (hv.same ▸ (e.property : e.val ∈ picked S.1.2))
  choose f hf using h₁
  choose g hg using h₂
  have he : Excess f₁ 0 + Excess f₂ 0 = (s.card:ℝ)*δ := by
    rw [← excess_eq hv.ba ha rfl hf, ← excess_eq hv.bb hb hv.same hg,← sum_add_distrib]
    calc
      _ = ∑ _ : s, δ := by
        apply sum_congr rfl
        intro e _
        dsimp [f₁,f₂]
        linarith [h.eq (i := f e) (j := g e) (e := e.val) ⟨hf e,hg e⟩]
      _ = _ := by simp
  simp only [Excess,f₁,f₂,sub_zero,sum_sub_distrib,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,s] at he
  rw [defect,Nat.cast_sub hv.common.1.card_le]
  unfold value score
  linarith

omit [Field K] in
theorem Shift.zero (h : Shift S x y x' y' 0) : x' = x ∧ y' = y :=
  ⟨funext (fun i => by linarith [(h.a i).1,(h.a i).2]),
    funext (fun j => by linarith [(h.b j).1,(h.b j).2])⟩

end WLMI.Layer
end

/-! # Lifting the shortest-path output to a price adjustment -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

variable {w : Wt n} {x' y' : Wt r} {δ : ℝ} {d : Tree r n} {z s : Key}

theorem whole_slack (hw : Grid w) (hx : Grid x) (hy : Grid y)
    (i j : Fin r) (e : Fin n) : Whole (real (slack (gaps w) (x,y) i j e)) :=
  (hx i).add ((hy j).sub ((hw e).sub whole_one))

theorem dist_a (hv : Valid D F S) (hs : SearchOK S (gaps w) (x,y) d)
    (hw : Grid w) (hx : Grid x) (hy : Grid y) (hi : d.1 i = some s) :
    Whole (real s) := by
  suffices ∀ k : ℕ, ∀ i s, d.1 i = some s → hops s ≤ k → Whole (real s) from
    this (hops s).toNat i s hi (Int.self_le_toNat _)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i t ht hk
    cases hi' : S.1.2 i with
    | none =>
      have he := Option.some.inj (ht.symm.trans (hs.src i hi'))
      rw [he,real_zero]; exact whole_zero
    | some f =>
      obtain ⟨j,hj⟩ := hv.mate hi'
      obtain ⟨u,e,s,_,hu,_,he⟩ :=
        hs.path _ _ ((hs.same i j f ⟨hi',hj⟩).symm.trans ht)
      have h₁ : hops t = hops s + 1 := by rw [he]; simp [slack]
      have h₂ := (hs.ht _ _ hu).1
      rw [he,real_add]
      exact (ih (hops s).toNat (by omega) u s hu (Int.self_le_toNat _)).add
        (whole_slack hw hx hy u j e)

theorem dist_b (hv : Valid D F S) (hs : SearchOK S (gaps w) (x,y) d)
    (hw : Grid w) (hx : Grid x) (hy : Grid y) (hj : d.2.1 j = some s) :
    Whole (real s) := by
  obtain ⟨u,e,t,_,hu,_,he⟩ := hs.path _ _ hj
  rw [he,real_add]
  exact (dist_a hv hs hw hx hy hu).add (whole_slack hw hx hy u j e)

def lifted (x y : Wt r) (d : Tree r n) (z : Key) :=
  realPrices (liftPrices (x,y) d z)

theorem dist_grid (hv : Valid D F S) (hs : SearchOK S (gaps w) (x,y) d)
    (hw : Grid w) (hx : Grid x) (hy : Grid y)
    (hc : Cheapest S (gaps w) (x,y) d (z,j,i,e)) :
    Whole (real z) ∧ Grid (lifted x y d z).1 ∧ Grid (lifted x y d z).2 := by
  obtain ⟨_,_,s,hi,he⟩ := hc.mem
  change z = s + slack (gaps w) (x,y) i j e at he
  have hz : Whole (real z) := by
    rw [he,real_add]; exact (dist_a hv hs hw hx hy hi).add (whole_slack hw hx hy _ _ _)
  refine ⟨hz,?_,?_⟩
  · intro u
    simp only [lifted,realPrices,liftPrices,real_sub,real_add,real_price]
    apply Whole.sub _ hz
    apply Whole.add (hx _)
    cases hu : d.1 u with
    | none => exact hz
    | some t => exact dist_a hv hs hw hx hy hu
  · intro v
    simp only [lifted,realPrices,liftPrices,real_sub,real_add,real_price]
    apply Whole.add (hy _)
    apply Whole.sub hz
    cases hv' : d.2.1 v with
    | none => exact hz
    | some t => exact dist_b hv hs hw hx hy hv'

theorem dist_caps (hv : Valid D F S) (hs : SearchOK S (gaps w) (x,y) d)
    (hp : Feasible S w x y) (hc : Cheapest S (gaps w) (x,y) d (z,j,i,e)) :
    0 ≤ real z ∧ Shift S x y (lifted x y d z).1 (lifted x y d z).2 (real z) := by
  obtain ⟨ha,hb⟩ := hs.cap_nonneg hv hp.nonneg hc.mem
  obtain ⟨har,hj,s,hi,he⟩ := hc.mem
  change d.2.1 j = none at hj
  change z = s + slack (gaps w) (x,y) i j e at he
  have hz : 0 ≤ z := he.symm ▸ add_nonneg (hs.nn _ _ hi) (hp.nonneg har).le
  refine ⟨real_mono hz,?_,?_,?_,?_,?_⟩
  · intro u hu; simp [lifted,realPrices,liftPrices,hs.src u hu]
  · intro v hv'; simp [lifted,realPrices,liftPrices,hs.dst v hv']
  · intro u
    have h : (d.1 u).getD z ≤ z := by
      cases hu : d.1 u with
      | none => exact le_rfl
      | some t => exact (hs.ahead _ _ _ _ _ _ har hi hj hu).trans_eq he.symm
    simp only [lifted,realPrices,liftPrices,real_sub,real_add,real_price]
    constructor <;> linarith [real_mono (ha u),real_mono h,real_zero]
  · intro v
    have h : 0 ≤ (d.2.1 v).getD z := by
      cases hu : d.2.1 v with
      | none => exact hz
      | some t =>
        cases hf : S.2.2 v with
        | none => rw [hs.dst v hf] at hu; contradiction
        | some f =>
          obtain ⟨u,hu'⟩ := hv.back hf
          exact hs.nn u t ((hs.same u v f ⟨hu',hf⟩).trans hu)
    simp only [lifted,realPrices,liftPrices,real_sub,real_add,real_price]
    constructor <;> linarith [real_mono (hb v),real_mono h,real_zero]
  · intro u v f hm
    have h := congrArg real (lift_matched (z := z) hs hm)
    simp only [real_add,real_price] at h
    exact h

end WLMI.Layer
end

/-! # A distance adjustment makes an admissible path available -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

variable {w : Wt n} {x' y' : Wt r} {δ : ℝ} {d : Tree r n} {z : Key}

theorem reached {P : KP r} {pr : Prev r n} {k : ℕ} {U V : Fin r → Prop}
    (hs : ∀ i, S.1.2 i = none → U i)
    (hm : ∀ i j e, Matched S i j e → V j → U i)
    (ha : ∀ i j e, Arc S i j e → w e = real (P.1 i) + real (P.2 j) + 1 → U i → V j)
    (hr : Trail S (gaps w) P pr j k) : V j := by
  induction hr with
  | @last i j e _ ht hi =>
    exact ha i j e ht.1 (by have := ht.weight; unfold gaps at this; linarith) (hs i hi)
  | @more i j e u f _ _ ht hx _ _ ih =>
    exact ha i j e ht.1 (by have := ht.weight; unfold gaps at this; linarith)
      (hm i u f hx ih)

structure Raised (S : Pair K r n) (w : Wt n) (x y x' y' : Wt r) (δ : ℝ) : Prop where
  shift : Shift S x y x' y' δ
  feasible : Feasible S w x' y'
  path : ¬ Blocked S w x' y'
  ints : Grid x' ∧ Grid y'
  whole : Whole δ
  nn : 0 ≤ δ

theorem Raised.positive (h : Raised S w x y x' y' δ) (hb : Blocked S w x y) :
    1 ≤ δ := by
  apply h.whole.step
  rcases h.nn.lt_or_eq with h'|h'
  · exact h'
  · subst δ
    obtain ⟨rfl,rfl⟩ := h.shift.zero
    exact (h.path hb).elim

theorem cost_label (hv : Valid D F S) (hs : SearchOK S (gaps w) (x,y) d)
    (hp : Feasible S w x y) (hw : Grid w) (hx : Grid x) (hy : Grid y)
    (hc : Cheapest S (gaps w) (x,y) d (z,j,i,e)) (hj : S.2.2 j = none) :
    Raised S w x y (lifted x y d z).1 (lifted x y d z).2 (real z) := by
  obtain ⟨hn,ht⟩ := dist_caps hv hs hp hc
  obtain ⟨hi,hg⟩ := dist_grid hv hs hw hx hy hc
  refine ⟨ht,⟨?_,fun hm => (hp.tight hm).trans (ht.eq hm).symm⟩,?_,hg,hi,hn⟩
  · intro a b f ha
    have hh := (hs.lift_bound_nonneg hv hp.nonneg hc).weight ha
    change w f - 1 ≤ (lifted x y d z).1 a + (lifted x y d z).2 b at hh
    linarith
  · rintro ⟨U,V,hh,hv',hm,ha⟩
    obtain ⟨_,_,hr⟩ := hs.route hv hc.mem hj
    exact hv' _ hj (reached hh hm ha hr)

variable [DecidableEq K] {t m : ℕ} (H : Fast.TreeCost K (Fin r) r t m)

def Reply (D F : Tab K r n) (S : Pair K r n) (w : Wt n) (x y : Wt r) :
    Cert.Response r n → Prop
  | .inl _ => ∀ s, Common D F s → s.card ≤ (picked S.1.2).card
  | .inr pl => ∃ δ, Raised S w x y pl.2.2.1 pl.2.2.2 δ

theorem reply (hv : Valid D F S) (hp : Feasible S w x y)
    (hw : Grid w) (hx : Grid x) (hy : Grid y) :
    Reply D F S w x y (Fast.search H S (gaps w) (x,y)) := by
  have step : ∀ z, Fast.Invariant H S (gaps w) (x,y) z →
      (∀ z', Fast.update H S (gaps w) (x,y) z = .inl z' →
        Fast.Invariant H S (gaps w) (x,y) z' ∧ unseen z'.1 < unseen z.1) ∧
      (∀ u, Fast.update H S (gaps w) (x,y) z = .inr u → Reply D F S w x y u) := by
    rintro ⟨d,c⟩ ⟨hs,ha⟩
    dsimp only at hs ha ⊢
    unfold Fast.update
    dsimp only
    cases ho : Fast.pick H (gaps w) c with
    | none =>
      refine ⟨by simp,?_⟩
      intro u hu; cases hu
      exact hs.cut hv (ha.empty ho)
    | some v =>
      rcases v with ⟨s,b,i,f⟩
      have hc := ha.chosen ho
      unfold Fast.hit
      dsimp only
      cases hb : S.2.2 b with
      | none =>
        refine ⟨by simp,?_⟩
        intro u hu; cases hu
        exact ⟨real s,cost_label hv hs hp hw hx hy hc hb⟩
      | some g =>
        obtain ⟨u,hu⟩ := hv.back hb
        simp only [locate_ok hv.ba hu,Option.getD_some]
        refine ⟨?_,by simp⟩
        intro z' hz; cases hz
        have he : d.1 u = none := (hs.same u b g ⟨hu,hb⟩).trans hc.mem.2.1
        exact ⟨⟨hs.extend_nonneg hv hp.nonneg hc ⟨hu,hb⟩,ha.revised he⟩,
          Nat.lt_of_succ_le (unseen_extend hc.mem.2.1).le⟩
  obtain ⟨u,hu,hu'⟩ := loop_total (P := Fast.Invariant H S (gaps w) (x,y)) (m := fun z => unseen z.1)
    (Q := Reply D F S w x y) (k := r+1) (x := Fast.start H S (x,y)) step
      ⟨initial_of_nonneg hp.nonneg,Fast.prepared H _ _ _⟩ (by simp [Fast.start,initial,unseen])
  rw [Fast.search,hu]
  exact hu'

def adjust (S : Pair K r n) (w : Wt n) (x y : Wt r) : Prices r :=
  match Fast.search H S (gaps w) (x,y) with
  | .inl _ => (x,y)
  | .inr pl => pl.2.2

theorem adjust_ok (hv : Valid D F S) (hp : Feasible S w x y)
    (hw : Grid w) (hx : Grid x) (hy : Grid y)
    {s : Finset (Fin n)} (hc : Common D F s) (hr : s.card = r) (hf : 0 < defect S) :
    ∃ δ, Raised S w x y (adjust H S w x y).1 (adjust H S w x y).2 δ := by
  have h := reply H hv hp hw hx hy
  unfold adjust
  cases he : Fast.search H S (gaps w) (x,y) with
  | inl g =>
    rw [he] at h
    have hm := h s hc
    unfold defect at hf
    omega
  | inr pl =>
    rw [he] at h
    exact h

end WLMI.Layer
end

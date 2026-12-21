import WLMI.Spec
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic.Abel

section
/-!
# Dual prices in two independently ordered dictionaries

Only row potentials are stored. A column of weight w can be priced on the
two sides iff xᵢ + yⱼ ≥ w for every pair of nonzero entries in that column.
The constant weight 1 special case will certify a maximum-cardinality cut.
-/
namespace WLMI
open Finset
variable {K : Type} [Field K] {r n : ℕ}

def Basic (A : Tab K r n) (a : Lab r n) : Prop :=
  ∀ i e, a i = some e → ∀ j, A j e = if j = i then 1 else 0

def Represents (D A : Tab K r n) : Prop :=
  ∀ (J : Type) [Fintype J] (f : J → Fin n) (c : J → K),
    (∀ i, ∑ e, c e * D i (f e) = 0) ↔ (∀ i, ∑ e, c e * A i (f e) = 0)

theorem Represents.same {D A : Tab K r n} (h : Represents D A) (s : Finset (Fin n)) :
    Indep D s ↔ Indep A s := by
  rw [Indep.test,Indep.test]
  simp only [h s Subtype.val]

structure Valid (D F : Tab K r n) (S : Pair K r n) : Prop where
  left : Represents D S.1.1
  right : Represents F S.2.1
  ba : Basic S.1.1 S.1.2
  bb : Basic S.2.1 S.2.2
  same : picked S.1.2 = picked S.2.2

variable {D F A B : Tab K r n} {a b : Lab r n} {S : Pair K r n} {w : Wt n}

theorem Basic.unique (h : Basic A a) {i j : Fin r} {e : Fin n}
    (hi : a i = some e) (hj : a j = some e) : i = j := by
  by_contra hn
  have he := (h i e hi i).symm.trans (h j e hj i)
  simp [hn] at he

theorem Basic.indep (h : Basic A a) : Indep A (picked a) := by
  apply Indep.test.mpr
  intro c hc e
  obtain ⟨i, hi⟩ := mem_picked.mp e.property
  have he := hc i
  rw [sum_eq_single e] at he
  · simpa [h _ _ hi] using he
  · intro f _ hf
    obtain ⟨j,hj⟩ := mem_picked.mp f.property
    have hn : i ≠ j := by
      rintro rfl
      exact hf (Subtype.ext <| Option.some.inj (hj.symm.trans hi))
    simp [h _ _ hj, hn]
  · simp

theorem Valid.common (h : Valid D F S) : Common D F (picked S.1.2) := by
  refine ⟨(h.left.same _).mpr h.ba.indep, ?_⟩
  rw [h.same]
  exact (h.right.same _).mpr h.bb.indep

theorem Valid.transport (h : Valid D F S) {s : Finset (Fin n)} (hc : Common D F s) :
    Common S.1.1 S.2.1 s := ⟨(h.left.same _).mp hc.1, (h.right.same _).mp hc.2⟩

/-- The two coordinates of a matched element are allowed to differ. -/
def Matched (S : Pair K r n) (i j : Fin r) (e : Fin n) : Prop :=
  S.1.2 i = some e ∧ S.2.2 j = some e

def Arc (S : Pair K r n) (i j : Fin r) (e : Fin n) : Prop :=
  S.1.1 i e ≠ 0 ∧ S.2.1 j e ≠ 0

theorem Valid.mate (h : Valid D F S) {i : Fin r} {e : Fin n} (hi : S.1.2 i = some e) :
    ∃ j, S.2.2 j = some e :=
  mem_picked.mp (h.same ▸ (mem_picked.mpr ⟨i,hi⟩ : e ∈ picked S.1.2))

theorem Valid.back (h : Valid D F S) {j : Fin r} {e : Fin n} (hj : S.2.2 j = some e) :
    ∃ i, S.1.2 i = some e :=
  mem_picked.mp (h.same.symm ▸ (mem_picked.mpr ⟨j,hj⟩ : e ∈ picked S.2.2))

def FloorAt (a : Lab r n) (x : Wt r) (l : ℝ) : Prop :=
  (∀ i, l ≤ x i) ∧ (∀ i, a i = none → x i = l)

structure Dual (S : Pair K r n) (w : Wt n) (p : Prices r) (l m : ℝ) : Prop where
  bound : ∀ i j e, Arc S i j e → w e ≤ p.1 i + p.2 j
  tight : ∀ i j e, Matched S i j e → w e = p.1 i + p.2 j
  lx : FloorAt S.1.2 p.1 l
  ly : FloorAt S.2.2 p.2 m

def Excess (x : Wt r) (l : ℝ) := ∑ i, (x i - l)

theorem excess_le {s : Finset (Fin n)} {x : Wt r} {l : ℝ} (hx : ∀ i, l ≤ x i)
    {f : s → Fin r} (hf : Function.Injective f) :
    ∑ e : s, (x (f e) - l) ≤ Excess x l := by
  rw [← sum_image (f := fun i => x i - l) (s := univ) (g := f) hf.injOn]
  exact sum_le_univ_sum_of_nonneg fun i => sub_nonneg.mpr (hx i)

theorem excess_eq {s : Finset (Fin n)} {x : Wt r} {l : ℝ} (ha : Basic A a)
    (hx : FloorAt a x l) (hs : s = picked a)
    {f : s → Fin r} (hf : ∀ e, a (f e) = some e.val) :
    ∑ e : s, (x (f e) - l) = Excess x l := by
  apply sum_of_injOn f
  · intro i _ j _ hij
    exact Subtype.ext (Option.some.inj ((hf i).symm.trans ((congrArg a hij).trans (hf j))))
  · exact fun _ _ => mem_univ _
  · intro i _ hn
    cases hi : a i with
    | none => exact sub_eq_zero.mpr (hx.2 i hi)
    | some e =>
      have he : e ∈ s := hs.symm ▸ (mem_picked.mpr ⟨i,hi⟩ : e ∈ picked a)
      exact (hn ⟨⟨e,he⟩, mem_univ _, ha.unique (hf ⟨e,he⟩) hi⟩).elim
  · exact fun _ _ => rfl

theorem wt_offset (s : Finset (Fin n)) (w : Wt n) (l m : ℝ) :
    wt w s = ∑ e : s, (w e.val - (l+m)) + s.card * (l+m) := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, sub_add_cancel]
  simp [wt, ← sum_attach s w, univ_eq_attach]

variable {p : Prices r} {l m : ℝ}

theorem Dual.upper (hd : Dual S w p l m) {s : Finset (Fin n)}
    (hc : Common S.1.1 S.2.1 s) :
    wt w s ≤ Excess p.1 l + Excess p.2 m + s.card * (l+m) := by
  obtain ⟨f,hf,fa⟩ := hc.1.support
  obtain ⟨g,hg,gb⟩ := hc.2.support
  rw [wt_offset s w l m]
  refine add_le_add ?_ le_rfl
  exact le_trans (b := ∑ e : s, ((p.1 (f e) - l) + (p.2 (g e) - m)))
    (sum_le_sum fun e _ => by linarith [hd.bound _ _ e.val ⟨fa e, gb e⟩])
    (by rw [sum_add_distrib]; exact add_le_add (excess_le hd.lx.1 hf) (excess_le hd.ly.1 hg))

theorem Dual.attained (hd : Dual S w p l m) (hv : Valid D F S) :
    wt w (picked S.1.2) = Excess p.1 l + Excess p.2 m + (picked S.1.2).card * (l+m) := by
  let s := picked S.1.2
  have h₁ : ∀ e : s, ∃ i, S.1.2 i = some e.val := fun e => mem_picked.mp e.property
  have h₂ : ∀ e : s, ∃ i, S.2.2 i = some e.val :=
    fun e => mem_picked.mp (hv.same ▸ (e.property : e.val ∈ picked S.1.2))
  choose f hf using h₁
  choose g hg using h₂
  rw [wt_offset _ w l m, ← excess_eq hv.ba hd.lx rfl hf, ← excess_eq hv.bb hd.ly hv.same hg,
    ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun e _ => by
    have h := hd.tight _ _ _ ⟨hf e, hg e⟩
    rw [h]
    ring

theorem Dual.best (hd : Dual S w p l m) (hv : Valid D F S) : Best D F w (picked S.1.2) := by
  refine ⟨hv.common, fun t ht hc => ?_⟩
  rw [hd.attained hv, ← hc]
  exact hd.upper (hv.transport ht)

theorem Dual.max_card (hd : Dual S (fun _ => 1) p 0 0) (hv : Valid D F S)
    {s : Finset (Fin n)} (hc : Common D F s) : s.card ≤ (picked S.1.2).card := by
  have he := hd.attained hv
  have hl := hd.upper (hv.transport hc)
  simp [wt] at he hl
  exact_mod_cast hl.trans_eq he.symm

end WLMI
end

/-! # Scalar scans and bounded iteration -/
noncomputable section
namespace WLMI

abbrev Key := Lex (ℝ × ℤ)
abbrev Cand (X : Type) := Option (Key × X)

def price (x : ℝ) : Key := toLex (x, 0)
def bid (x : ℝ) : Key := toLex (x, -1)
def real (x : Key) := (ofLex x).1
def hops (x : Key) := (ofLex x).2

@[simp] theorem real_zero : real 0 = 0 := rfl
@[simp] theorem real_add (x y : Key) : real (x+y) = real x + real y := rfl
@[simp] theorem real_sub (x y : Key) : real (x-y) = real x - real y := rfl
@[simp] theorem real_price (x : ℝ) : real (price x) = x := rfl
@[simp] theorem real_bid (x : ℝ) : real (bid x) = x := rfl
@[simp] theorem hops_zero : hops 0 = 0 := rfl
@[simp] theorem hops_add (x y : Key) : hops (x+y) = hops x + hops y := rfl
@[simp] theorem hops_sub (x y : Key) : hops (x-y) = hops x - hops y := rfl
@[simp] theorem hops_price (x : ℝ) : hops (price x) = 0 := rfl
@[simp] theorem hops_bid (x : ℝ) : hops (bid x) = -1 := rfl

theorem real_mono {x y : Key} (h : x ≤ y) : real x ≤ real y :=
  (Prod.Lex.le_iff.mp h).elim le_of_lt (fun h => le_of_eq h.1)

theorem key_nonneg {x : Key} (h : 0 ≤ real x) (k : 0 ≤ hops x) : 0 ≤ x :=
  Prod.Lex.le_iff.mpr (h.lt_or_eq.imp id (fun e => ⟨e, k⟩))

variable {X Y : Type} {n : ℕ}

/-- Leftmost minimum. Only the real component and the integer hop count are compared. -/
def better (a b : Cand X) : Cand X :=
  match a,b with
  | none, _ => b
  | _, none => a
  | some x, some y => if x.1 ≤ y.1 then a else b

def scan (f : Fin n → Cand X) : Cand X :=
  (List.finRange n).foldr (fun i acc => better (f i) acc) none

theorem better_mem {x y : Cand X} {z : Key × X} (h : better x y = some z) :
    x = some z ∨ y = some z := by
  cases x <;> cases y <;> simp [better] at h ⊢
  · exact h
  · exact h
  · split at h <;> simp_all

theorem better_le {x y : Cand X} {z : Key × X} (h : x = some z ∨ y = some z) :
    ∃ u, better x y = some u ∧ u.1 ≤ z.1 := by
  rcases h with rfl | rfl
  · cases y with
    | none => exact ⟨_, rfl, le_rfl⟩
    | some y =>
      by_cases hy : z.1 ≤ y.1
      · exact ⟨z, by simp [better,hy], le_rfl⟩
      · exact ⟨y, by simp [better,hy], le_of_not_ge hy⟩
  · cases x with
    | none => exact ⟨_, rfl, le_rfl⟩
    | some x =>
      by_cases hx : x.1 ≤ z.1
      · exact ⟨x, by simp [better,hx], hx⟩
      · exact ⟨z, by simp [better,hx], le_rfl⟩

theorem scan_mem {f : Fin n → Cand X} {z : Key × X} (h : scan f = some z) :
    ∃ i, f i = some z := by
  unfold scan at h
  generalize List.finRange n = l at h
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rcases better_mem h with h₁ | h₂
    · exact ⟨i,h₁⟩
    · exact ih h₂

theorem scan_le {f : Fin n → Cand X} {z : Key × X} {i : Fin n} (h : f i = some z) :
    ∃ u, scan f = some u ∧ u.1 ≤ z.1 := by
  have hi := List.mem_finRange i
  unfold scan
  generalize List.finRange n = l at hi ⊢
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hin
    · exact better_le (.inl h)
    obtain ⟨u, hu, hl⟩ := ih hin
    obtain ⟨v,hv,hl'⟩ := better_le (x := f j) (.inr hu)
    exact ⟨v,hv,hl'.trans hl⟩

def locate {r : ℕ} (a : Lab n r) (e : Fin r) : Option (Fin n) :=
  (scan fun i => if a i = some e then some (0,i) else none).map Prod.snd

theorem locate_ok {K : Type} [Field K] {r : ℕ} {A : Tab K n r} {a : Lab n r}
    (ha : Basic A a) {i : Fin n} {e : Fin r} (hi : a i = some e) : locate a e = some i := by
  let f : Fin n → Cand (Fin n) := fun j => if a j = some e then some (0,j) else none
  obtain ⟨v,hv,_⟩ := scan_le (f := f) (i := i) (z := (0,i)) (by simp [f,hi])
  obtain ⟨j,hj⟩ := scan_mem hv
  dsimp [f] at hj
  split at hj
  · rename_i he
    rw [← Option.some.inj hj] at hv
    have hji := ha.unique he hi
    change (scan f).map Prod.snd = _
    rw [hv, hji]
    rfl
  · contradiction

/-- A fixed upper limit on the number of calls. Exhaustion is explicit. -/
def loop (f : X → X ⊕ Y) : ℕ → X → Option Y
  | 0, _ => none
  | k+1, x => match f x with
    | .inl x' => loop f k x'
    | .inr y => some y

theorem loop_total {f : X → X ⊕ Y} {P : X → Prop} {m : X → ℕ} {Q : Y → Prop}
    (step : ∀ x, P x →
      (∀ x', f x = .inl x' → P x' ∧ m x' < m x) ∧ (∀ y, f x = .inr y → Q y))
    {k : ℕ} {x : X} (hx : P x) (hk : m x < k) : ∃ y, loop f k x = some y ∧ Q y := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [loop]
    cases h : f x with
    | inl x' =>
      obtain ⟨hp,hm⟩ := (step x hx).1 _ h
      exact ih hp (by omega)
    | inr y => exact ⟨y, rfl, (step x hx).2 _ h⟩

end WLMI
end

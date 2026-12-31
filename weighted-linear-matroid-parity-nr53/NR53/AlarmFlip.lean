import NR53.AlarmAxes
import NR53.AlarmSweepCost

/-! Changing velocity on one interval affects the opposite bank as a target operation. The source bank is separately rewritten only when the active set changes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
variable {Q V : Bool → ℕ → ℤ} {B : Grid F}
variable {q : ℕ × ℕ} {v : ℤ} {V' : Axis}

def adjust (u : Plan) (z : Banks) (b : Bool) (q : ℕ × ℕ) (v : ℤ) : Banks :=
  changeSide z (!b) (swing (depth u (!b)) (side z (!b)) q (slope v))

def shifted (P : Clocks) (b : Bool) (q : ℕ × ℕ) (v : ℤ) : Clocks :=
  changeSide P (!b) (pace (side P (!b)) q (slope v))

def retune (V : Axis) (b : Bool) (q : ℕ × ℕ) (v : ℤ) : Axis :=
  fun c j => if c = b ∧ q.1 ≤ j ∧ j < q.2 then v else V c j

def renew (u : Plan) (z : Banks) (b : Bool) (i w : ℕ) : Banks :=
  changeSide z b (sweep (sources u b) (depth u b) (side z b) i w (width u b))

def reset (K : Keys) (b : Bool) (i w : ℕ) : Keys :=
  changeSide K b (column (side K b) i w)

theorem Both.adjust (e : Both u P K z) :
    Both u (shifted P b q v) K (Alarm.adjust u z b q v) := by
  intro c
  by_cases r : c = !b
  · subst c
    rw [shifted,Alarm.adjust,same_side,same_side];exact (e _).swing
  rw [shifted,Alarm.adjust,other_side _ _ r,other_side _ _ r];exact e c

theorem Both.renew (e : Both u P K z) (l : Sized u) (h : i < sources u b) :
    Both u P (reset K b i w) (Alarm.renew u z b i w) := by
  intro c
  by_cases r : c = b
  · subst c
    rw [reset,Alarm.renew,same_side,same_side,l b];exact (e _).sweep h
  rw [reset,Alarm.renew,other_side _ _ r,other_side _ _ r];exact e c

theorem retune_speeds (e : Speeds u V) (h : Rate v) :
    Speeds u (retune V b q v) := by
  intro c i a
  unfold retune
  split
  · exact h
  · exact e _ _ a

theorem Aligned.adjust (e : Aligned u P t Q V) (l : q.2 ≤ sources u b) :
    Aligned u (shifted P b q v) t Q (retune V b q v) := by
  constructor
  · intro c j h
    by_cases r : c = !b
    · subst c
      rw [shifted,same_side,pace,e.1 _ _ h,retune]
      simp only [Bool.not_not,true_and]
      split_ifs <;> rfl
    have a : (!c) ≠ b := by cases c <;> cases b <;> simp at r ⊢
    rw [shifted,other_side _ _ r,e.1 _ _ h]
    simp [retune,a]
  · intro c j p a
    by_cases r : c = !b
    · subst c
      have s : ¬(q.1 ≤ j ∧ j < q.2) := by simp at p;omega
      rw [shifted,same_side,pace,ite_eq_right s];exact e.2 _ _ p a
    rw [shifted,other_side _ _ r];exact e.2 _ _ p a

/-! A source activation can add at most one registration per opposite target. A deactivation adds none. The bound includes padding keys whether or not they participate in selection. -/
theorem reset_score :
    score (reset K b i w) x =
      if x.1 = b ∧ x.2.2 = i then w else score K x := by
  rw [score,reset]
  by_cases a : x.1 = b
  · rw [a,same_side,column,store]
    simp [score,a]
  rw [other_side _ _ a,ite_eq_right (fun v => a v.1)]
  rfl

theorem reset_subset (s : Sized u) :
    stock u (reset K b i w) ⊆ stock u K ∪
      (Finset.range (width u b)).image (fun j => (b,j,i)) := by
  intro x h
  obtain ⟨l,v⟩ := mem_stock.mp h
  rw [reset_score] at v
  split at v
  next e =>
    rcases x with ⟨a,j,k⟩
    change a = b ∧ k = i at e
    obtain ⟨rfl,rfl⟩ := e
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr (by rw [s];exact l.1),rfl⟩)
  · exact mem_union_left _ (mem_stock.mpr ⟨l,v⟩)

theorem reset_empty :
    stock u (reset K b i 0) ⊆ stock u K := by
  intro x h
  obtain ⟨l,v⟩ := mem_stock.mp h
  rw [reset_score] at v
  split at v
  · exact (lt_irrefl _ v).elim
  · exact mem_stock.mpr ⟨l,v⟩

theorem reset_stock (s : Sized u) :
    (stock u (reset K b i w)).card ≤ (stock u K).card + (if w = 0 then 0 else width u b) := by
  split
  next e => subst w;rw [add_zero];exact card_le_card reset_empty
  exact (card_le_card (reset_subset s)).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le.trans (card_range _).le) _))

/-! A batch reassignment within a fixed set of active sources leaves all intercepts untouched. Only one target-side interval operation is needed, even for a wide batch. -/
def SameActive (u : Plan) (V V' : Axis) :=
  ∀ b j, j < sources u b → (V b j = -1 ↔ V' b j = -1)

theorem Synced.reuse (a : Synced u P K t Q V) (l : q.2 ≤ sources u b)
    (g : Rate v) (m : SameActive u V (retune V b q v)) :
    Synced u (shifted P b q v) K t Q (retune V b q v) := by
  refine ⟨a.covers,retune_speeds a.rates g,a.clocks.adjust l,?_,?_⟩
  · intro x e t
    have h := a.sound _ e t
    exact ⟨(m _ _ e.1).mp h.1,h.2⟩
  · intro x e c l
    exact a.complete _ e ((m _ _ e.1).mpr c) l

theorem reuse_ok (g : ∀ j, q.1 ≤ j → j < q.2 → (V b j = -1 ↔ v = -1)) :
    SameActive u V (retune V b q v) := by
  intro c i _
  unfold retune
  split
  next e =>
    rw [e.1]
    exact g _ e.2.1 e.2.2
  · rfl

def freshKey (E : ℤ) (t : ℕ) (y v : ℤ) :=
  if v = -1 then index E (intercept t y) else 0

theorem fresh_pos {E y : ℤ} (e : intercept t y < E) :
    0 < freshKey E t y v ↔ v = -1 := by
  rw [freshKey]
  unfold index
  split_ifs <;> omega

theorem fresh_link {E y : ℤ} (e : intercept t y < E) (a : 0 < freshKey E t y v) :
    v = -1 ∧ E-(freshKey E t y v:ℤ) = intercept t y := by
  have m := (fresh_pos e).mp a
  exact ⟨m,by rw [freshKey,ite_eq_left m,decode e]⟩

theorem point_rate (c : Bool) (j : ℕ) :
    retune V b (i,i+1) v c j = if c = b ∧ j = i then v else V c j := by
  unfold retune
  simp only [show (i,i+1).1 ≤ j ∧ j < (i,i+1).2 ↔ j = i by dsimp;omega]

/-! Read the actual price from a target tree, then change its velocity and refresh the entire outgoing column. Neither the price vector nor the reversed intercept is supplied as a free lookup. -/
def quote (u : Plan) (z : Banks) (t : ℕ) (b : Bool) (i : ℕ) :=
  price t (depth u (!b)) (side z (!b)) i

def refreshed (u : Plan) (z : Banks) (t : ℕ) (b : Bool) (i : ℕ) (v : ℤ) :=
  let w := freshKey u.1 t (quote u z t b i) v
  renew u (adjust u z b (i,i+1) v) b i w

theorem Synced.quote (s₀ : Synced u P K t Q V) (a : Both u P K z) (h : i < sources u b) :
    Alarm.quote u z t b i = Q b i := by
  have p : i < sources u (!(!b)) := by simpa using h
  exact (a (!b)).price (p.trans_le (s₀.covers _))
    (by rw [s₀.clocks.1 _ _ p];simp)

theorem Synced.refresh (s₀ : Synced u P K t Q V)
    (h : i < sources u b) (e : intercept t (Q b i) < u.1) (r : Rate v) :
    Synced u (shifted P b (i,i+1) v) (reset K b i (freshKey u.1 t (Q b i) v))
      t Q (retune V b (i,i+1) v) := by
  refine ⟨s₀.covers,retune_speeds s₀.rates r,s₀.clocks.adjust h,?_,?_⟩
  · intro x l g
    rw [reset_score] at g ⊢
    rw [point_rate]
    by_cases a : x.1 = b ∧ x.2.2 = i
    · rw [ite_eq_left a] at g
      rw [ite_eq_left a,ite_eq_left a,a.1,a.2]
      exact fresh_link e g
    rw [ite_eq_right a] at g
    rw [ite_eq_right a,ite_eq_right a]
    exact s₀.sound x l g
  · intro x l a g
    rw [point_rate] at a
    rw [reset_score]
    split
    next s => rw [ite_eq_left s] at a;exact (fresh_pos e).mpr a
    next s => rw [ite_eq_right s] at a;exact s₀.complete x l a g

theorem Both.refreshed (a : Both u P K z) (s₀ : Synced u P K t Q V) (l : Sized u)
    (h : i < sources u b) :
    Both u (shifted P b (i,i+1) v) (reset K b i (freshKey u.1 t (Q b i) v))
      (Alarm.refreshed u z t b i v) := by
  rw [Alarm.refreshed,s₀.quote a h]
  exact a.adjust.renew l h

end NR53.Alarm

import NR53.StreakExtract
import NR53.PrefixCost
import NR53.SeekPaid
import NR53.FlagScan

/-! A scan state retains the shelf and one certificate for every live cumulative cell. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Rapid
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
variable {w : Layer F} {l q m : ℕ}

structure Good (n : ℕ) (z : Layer F) : Prop where
  sums : ∀ i : Fin n, Pile.Sums i.val (z.2.2 i.val)
  shelves : ∃ (a : Fin n → Fin n) (p : Fin n → ℤ) (h : Fin n → Pile F)
    (S : Set (Fin n)) (T : Fin n → FamilyOut F (Fin n)) (s π : Fin n → ℤ),
    Covers z a p h S ∧ (∀ j ∈ S, Shelf s p h j (part a j) (T j)) ∧
      ∀ j ∈ S, Past h π p j (part a j)

theorem Good.size (g : Good n z) : z.1.1.1 = n := by
  obtain ⟨_,_,_,_,_,_,_,v,_⟩ := g.shelves
  exact v.size

theorem Good.opened (g : Good n z) (w : pending z = true) :
    Good n (kids z) ∧ Good n (tail z) ∧ Roll.depth (kids z) < Roll.depth z ∧
    Roll.depth (tail z) < Roll.depth z ∧ ∃ (a : Fin n → Fin n) (p : Fin n → ℤ)
      (h : Fin n → Pile F) (S : Set (Fin n)) (j : Fin n) (d : Plate F n) (t : ℕ)
      (s : Fin n → ℤ) (P : FamilyOut F (Fin n)),
      AtHead z a p h S j d t ∧ d.Inside s j (part a j) P ∧
      ∀ i : Fin n, a i = j → TrueBelow (z.2.2 i.val) := by
  obtain ⟨a,p,h,S,T,s,π,f,r,q⟩ := g.shelves
  have k₁ (i : Fin n) : Pile.Sums i.val ((kids z).2.2 i.val) := by
    simp only [kids,f.size,tab_in _ _ i.isLt]
    split
    · exact (g.sums i).pop
    exact Pile.Sums.empty rfl
  have k₂ (i : Fin n) : Pile.Sums i.val ((tail z).2.2 i.val) := by
    simp only [tail,isolate,f.size,tab_in _ _ i.isLt,Bool.false_eq_true,ite_false]
    split
    · exact Pile.Sums.empty rfl
    exact g.sums i
  obtain ⟨_,i,v,t₀,h₀⟩ := f.choose fun y => Bool.false_ne_true ((f.quiet y).symm.trans w)
  have y := less i f.size ((f.head i v).trans h₀.symm)
    (by rw [(f.old i v).height];exact t₀)
  set j := a i
  have t₃ := q j v
  cases r j v with
  | flat _ _ b' _ =>
    exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
  | @high _ _ _ _ _ d t x _ h₁ l₀ r₀ c a₀ j₀ _ z₀ =>
    have u : AtHead z a p h S j d t := ⟨f,v,x,h₀,l₀,r₀,c⟩
    refine ⟨⟨k₁,_,_,_,_,_,_,_,u.inner a₀,j₀,fun _ w => t₃.previous c a₀ l₀ r₀ w⟩,
      ⟨k₂,a,p,h,_,T,s,π,u.rest,fun _ h => r _ h.1,fun _ h => q _ h.1⟩,
      y.1,y.2,_,_,_,_,_,_,_,_,_,u,a₀,?_⟩
    intro i b l e
    have v := f.old i (u.here b)
    rw [v.cells _ e]
    exact (t₃ i b).1.below l (by rwa [← v.height])

/-! A run can continue while every member remains live and no other member has led a cell. -/
def own (h : Pile F) := (Pile.prefixAt h h.2.1).2.1

def clear (h : Pile F) (i j q : ℕ) := decide (q < h.2.1) &&
  (decide (i = j) || decide (own h = own (Pile.sliceAt h q)))

def probe (z : Layer F) (q : ℕ) := !(flagged z.1.1.1 fun i =>
  area z (pivot z) i && !clear (z.2.2 i) i (pivot z) q)

def limit (z : Layer F) := if pending z then (z.2.2 (pivot z)).2.1 else 0
def gate (z : Layer F) (q : ℕ) := Seek.checkAt (probe z) (limit z) q
def width (z : Layer F) := Seek.count (probe z) (limit z)
def effort (z : Layer F) := Seek.effort (probe z) (limit z)

theorem clear_iff {x : Pile F} {i j : ℕ} :
    clear x i j q = true ↔ q < x.2.1 ∧ (i = j ∨ own x = own (Pile.sliceAt x q)) := by
  simp [clear]

theorem gate_iff : gate z q = true ↔ q < limit z ∧
    ∀ i < z.1.1.1, area z (pivot z) i = true → clear (z.2.2 i) i (pivot z) q = true := by
  simp only [gate,Seek.checkAt,probe,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    ← Bool.not_eq_true,flagged_iff]
  simp

theorem lower {x : Pile F} {i : ℕ} (r : Pile.Sums i x) (m : q ≤ l) (a : l ≤ x.2.1) :
    own (Pile.sliceAt x l) ≤ own (Pile.sliceAt x q) := by
  induction l, m using Nat.le_induction with
  | base => exact le_rfl
  | succ l m ih =>
    refine le_trans ?_ (ih (by omega))
    have r' := r.slice l
    have t : 0 < (Pile.sliceAt x l).2.1 := by rw [Pile.slice_height]; omega
    have y : Pile.sliceAt x (l+1) = Pile.pop (Pile.sliceAt x l) := by
      rw [Pile.slice_agrees,Pile.slice_agrees,Function.iterate_succ_apply']
    rw [y,own,own,r'.head t]
    exact Nat.le_add_right _ _

theorem clear_mono {x : Pile F} {i j : ℕ} (r : Pile.Sums i x)
    (b : clear x i j l = true) (m : q ≤ l) : clear x i j q = true := by
  rw [clear_iff] at *
  refine ⟨m.trans_lt b.1,?_⟩
  rcases b.2 with y|y
  · exact Or.inl y
  right
  have e := lower r (Nat.zero_le q) (m.trans b.1.le)
  rw [Pile.slice_zero] at e
  exact le_antisymm (y.trans_le (lower r m b.1.le)) e

theorem Good.mono (g : Good n z) (l q : ℕ) (m : q ≤ l)
    (b : gate z l = true) : gate z q = true := by
  rw [gate_iff] at b ⊢
  exact ⟨m.trans_lt b.1,fun i u v =>
    clear_mono (g.sums ⟨i,u.trans_eq g.size⟩) (b.2 _ u v) m⟩

/-! The current pin is present. Equivalence of the one-step arithmetic test with continued activity and the pin condition. -/
def band (z : Layer F) := area z (pivot z)

theorem band_info {o : ℕ} (a : o < z.1.1.1) (v : band z o = true) :
    0 < (z.2.2 o).2.1 ∧ z.1.2.1 o = pivot z := by
  simpa [band,area,tab_in _ _ a,active] using v

structure Focus (z : Layer F) : Prop where
  pending : Roll.pending z = true
  valid : pivot z < z.1.1.1
  self : band z (pivot z) = true

theorem Good.focus (g : Good n z) (a : pending z = true) : Focus z := by
  obtain ⟨_,_,_,_,_,_,_,_,j,_,_,_,_,u,_,_⟩ := g.opened a
  refine ⟨a,u.chosen.trans_lt (j.isLt.trans_eq g.size.symm),?_⟩
  rw [u.chosen]
  exact (u.mask j).mpr u.fixed

theorem Focus.gate_test (f : Focus z) :
    gate z q = true ↔ ∀ i < z.1.1.1, band z i = true →
      clear (z.2.2 i) i (pivot z) q = true := by
  rw [gate_iff]
  apply and_iff_right_of_imp
  intro h
  rw [limit,ite_eq_left f.pending]
  exact (clear_iff.mp (h _ f.valid f.self)).1

theorem Focus.begin (f : Focus z) : gate z 0 = true := by
  rw [f.gate_test]
  intro i h a
  exact clear_iff.mpr ⟨(band_info h a).1,Or.inr (by rw [Pile.slice_zero])⟩

theorem one_clear {x : Pile F} {i j : ℕ} (s : Pile.Sums i x)
    (t : TrueBelow x) (l : 0 < x.2.1) :
    clear x i j 1 = true ↔ 0 < (Pile.pop x).2.1 ∧ (i = (Pile.top x).2.1 → i = j) := by
  have e : own x = own (Pile.pop x) + (if i = (Pile.top x).2.1 then (Pile.top x).1 else 0) := by
    unfold own; rw [s.head l]
  have v : 1 < x.2.1 ↔ 0 < (Pile.pop x).2.1 := by simp only [Pile.pop]; omega
  rw [clear_iff,v,Pile.slice_step,Pile.slice_zero,e,and_congr_right_iff]
  intro h
  have m : (Pile.top x).1 ≠ 0 := mt (t (x.2.1-1) (by omega)).mp h.ne'
  by_cases u : i = (Pile.top x).2.1 <;> simp [u,m]

theorem next_clear {x : Pile F} {i j : ℕ} (b : clear x i j 1 = true) :
    clear x i j (q+1) = true ↔ clear (Pile.pop x) i j q = true := by
  rw [clear_iff,Pile.slice_step,Pile.slice_zero] at b
  rw [clear_iff,clear_iff,Pile.slice_step]
  have v : q+1 < x.2.1 ↔ q < (Pile.pop x).2.1 := by simp only [Pile.pop];omega
  rcases b.2 with h|h <;> simp [v,h]

end NR53.Phys.Reader.Collect.Rapid

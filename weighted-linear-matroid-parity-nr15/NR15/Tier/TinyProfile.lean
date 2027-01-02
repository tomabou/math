import NR15.Tier.TinyRun
import NR53.PrintCuts

/-! The erased evolution tells us exactly which suffix of each
pile consists of two-coordinate resets. The relevant interval
runs upward from cell zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Tiny
open NR53 NR53.Phys NR53.Phys.Bands Finset Matrix Skew Skew.Hubs Front Wedge Classical
open Packing PlateUse Level NR15.Trace
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n}
  {a b root mate : Fin n → Fin n}
  {A B : Matrix (Fin n) (Fin n) F} {y : Fin n → F}
  {u : Fin n → Fin n → F} {d : Plate F n} {P : FamilyOut F (Fin n)} {t : ℕ}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {X : Cabinet F} {σ : Fin n → ℕ}

def lane (X : Cabinet F) (i : ℕ) : Lane F := (i,X.1.1.1.1.2.1 i,X.2 i)

theorem atHead (v : Level.Sound n X) (q : Slice X σ h a)
    (w : ¬ IndexStack.wide j (fiber a j)) (e : a i = j) :
    lead (lane X i.val) (countAt X σ i) = j.val := by
  have d := q.depth i
  have o := all_small v q w e
  have u := (head_eq v d).symm.trans (congrArg Fin.val ((q.pin i).symm.trans e))
  rw [countAt,max_eq_left o]
  change (if depth X i.val - σ i = depth X i.val then X.1.1.1.1.2.1 i.val
    else ((X.2 i.val).2.2 (depth X i.val-σ i)).2.1) = _
  unfold Level.label at u
  simp only [show (depth X i.val - σ i = depth X i.val) = (σ i = 0) from propext (by omega)]
  exact u

structure TogetherAt (X : Cabinet F) (i k : Fin n) (b : ℕ) : Prop where
  same : ∀ l, 0 < l → l ≤ b → lead (lane X i.val) l = lead (lane X k.val) l
  pair : ∀ l, 0 < l → l ≤ b → lead (lane X i.val) l = i.val ∨ lead (lane X i.val) l = k.val
  base : ∀ l, l < b → lead (lane X i.val) (l+1) = i.val → gain (lane X i.val) l = 0

theorem add {m : ℕ} (a : TogetherAt X i k m)
    (f : lead (lane X i.val) (m+1) = lead (lane X k.val) (m+1))
    (l : lead (lane X i.val) (m+1) = i.val ∨ lead (lane X i.val) (m+1) = k.val)
    (d : lead (lane X i.val) (m+1) = i.val → gain (lane X i.val) m = 0) :
    TogetherAt X i k (m+1) := by
  constructor
  · intro r p h
    rcases h.eq_or_lt with h|h
    · rwa [h]
    exact a.same r p (Nat.lt_succ_iff.mp h)
  · intro r p h
    rcases h.eq_or_lt with h|h
    · rwa [h]
    exact a.pair r p (Nat.lt_succ_iff.mp h)
  intro r h
  rcases (Nat.lt_succ_iff.mp h).eq_or_lt with h|h
  · rwa [h]
  exact a.base _ h

set_option maxHeartbeats 1000000
theorem profile (v : Level.Sound n X) (w : Mates root mate)
    (e : Evolution F γ root s h a p T D g) (q : Slice X σ h a) (i : Fin n) :
    countAt X σ i = countAt X σ (mate i) ∧ TogetherAt X i (mate i) (countAt X σ i) := by
  induction e generalizing σ with
  | base z e =>
    have y (k : Fin n) : countAt X σ k = 0 := by rw [countAt,at_base q z];omega
    rw [y,y]
    exact ⟨rfl,fun _ _ _ => by omega,fun _ _ _ => by omega,fun _ _ => by omega⟩
  | fresh r _ wide _ ih =>
    rw [← no_step v q wide]
    exact ih (q.pull v (opening r.fixed r.branch))
  | again r _ label _ ih =>
    rw [← no_step v q (reused_wide r label)]
    exact ih (q.pull v (opening r.fixed r.branch))
  | @reset E V _ _ _ h a p j d P t T D g r _ tiny z ih =>
    obtain ⟨t,y⟩ := ih (q.pull v (opening r.fixed r.branch))
    obtain ⟨_,_,u⟩ := sound r
    have k := u.cover _ _ (w.fixed i)
    by_cases b : a i = j
    · have b' := k.trans b
      obtain ⟨h₁,_,β⟩ := one_step v q r tiny b
      obtain ⟨h₂,_⟩ := one_step v q r tiny b'
      have f := atHead v q tiny b
      have f' := atHead v q tiny b'
      rw [h₁] at f
      rw [h₂,← t] at f'
      rw [h₁,h₂,← t]
      refine ⟨rfl,add y (f.trans f'.symm) ?_ ?_⟩
      · rw [f]
        by_cases c : j = i
        · exact .inl (congrArg Fin.val c)
        exact .inr (congrArg Fin.val (w.other i j (z.mates i (b.trans r.branch.fixed.symm)).symm c))
      intro s
      have g : i = j := Fin.ext (s.symm.trans f)
      subst i
      exact β.trans (pivot_zero r)
    have b' : a (mate i) ≠ j := by rwa [k]
    have c {l : Fin n} (g : a l ≠ j) : countAt X (raised σ a j) l = countAt X σ l := by
      simp [countAt,raised,g]
    rw [c b,c b'] at t
    rw [c b] at y
    exact ⟨t,y⟩

end NR15.Tier.Tiny

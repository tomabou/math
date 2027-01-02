import NR53.StrandSupport
import NR53.CueNearby
import NR53.UnionCost

/-! Scan each correction once. The left and right names form a list of the incident coordinates, with repetitions allowed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand

abbrev Links := Union.Links × Ids
def empty : Links := (Union.empty,Reserve.blank.1)
def other (a : Strip F) (i : ℕ) := (a.2.2 i).1
def extend (a : Strip F) (H : ℕ) (g : Links) (i : ℕ) : Links :=
  if Cue.bent a i then
    (Union.merge g.1 H i (other a i),pushId (other a i) (pushId i g.2))
  else g
def make (a : Strip F) (H : ℕ) (d : Ids) := Tape.fold (extend a H) empty d

theorem volume (a : Strip F) (H : ℕ) (d : Ids) :
    (make a H d).2.1 ≤ 2*d.1 := by
  rcases d with ⟨u,f⟩
  induction u with
  | zero => exact le_rfl
  | succ u ih =>
    change (extend a H (make a H (u,f)) (f u)).2.1 ≤ 2*(u+1)
    change (make a H (u,f)).2.1 ≤ 2*u at ih
    unfold extend
    split
    · change (make a H (u,f)).2.1+1+1 ≤ _
      omega
    omega

theorem list_spec (a : Strip F) (H : ℕ) (d : Ids) (j : ℕ) :
    occurs (make a H d).2 j ↔ ∃ i, occurs d i ∧ Cue.bent a i = true ∧
      (i = j ∨ other a i = j) := by
  rcases d with ⟨u,f⟩
  induction u with
  | zero => simp [make,Tape.fold,scan,empty,Reserve.blank,occurs]
  | succ u ih =>
    have w (i) : occurs (u+1,f) i ↔ occurs (u,f) i ∨ f u = i :=
      Nat.exists_lt_succ_right
    change occurs (extend a H (make a H (u,f)) (f u)).2 j ↔ _
    simp only [w,or_and_right,exists_or,exists_eq_left']
    rw [extend]
    split
    next h =>
      simp only [occurs_push,ih,h,true_and]
      exact or_assoc
    next h => simp [ih,h]

/-! The represented equivalence relation is contained in every partition respecting the nonzero pairs. -/
def Joined (a : Strip F) (d : Ids) (b : Fin n → Fin n) :=
  (∀ i : Fin n, occurs d i.val → Cue.bent a i.val = true →
    ∀ j : Fin n, other a i.val = j.val → b i = b j) ∧
  ∀ p : Fin n → Prop, (∀ i : Fin n, occurs d i.val → Cue.bent a i.val = true →
    ∀ j : Fin n, other a i.val = j.val → (p i ↔ p j)) →
    ∀ i j, b i = b j → (p i ↔ p j)

theorem preserves {x y i j : Fin n} (g : b i = b j) :
    Union.join b x y i = Union.join b x y j := by simp [Union.join,g]

theorem kept {x y : Fin n} (p : Fin n → Prop)
    (z : ∀ i j, b i = b j → (p i ↔ p j)) (e : p x ↔ p y) :
    ∀ i j, Union.join b x y i = Union.join b x y j → (p i ↔ p j) := by
  intro i j h
  unfold Union.join at h
  split_ifs at h with a l l
  · exact (z i y a).trans (z j y l).symm
  · exact (z i y a).trans (e.symm.trans (z x j h))
  · exact (z i x h).trans (e.trans (z j y l).symm)
  · exact z i j h

theorem joined (r : logFactor n ≤ H)
    (v : ∀ i, occurs d i → Cue.bent a i = true → i < n ∧ other a i < n) :
    ∃ b : Fin n → Fin n, Union.Represents Fin.val b (make a H d).1 ∧ Joined a d b := by
  rcases d with ⟨u,f⟩
  induction u with
  | zero =>
    refine ⟨id,Union.singletons Fin.val_injective,?_,?_⟩
    · intro i h;exact False.elim (Nat.not_lt_zero _ h.choose_spec.1)
    · exact fun p _ i j e => iff_of_eq (congrArg p e)
  | succ u ih =>
    have w (i) : occurs (u+1,f) i ↔ occurs (u,f) i ∨ f u = i :=
      Nat.exists_lt_succ_right
    obtain ⟨b,t,h,g⟩ := ih (fun i l => v i ((w i).mpr (.inl l)))
    change ∃ c : Fin n → Fin n, Union.Represents Fin.val c
      (extend a H (make a H (u,f)) (f u)).1 ∧ _
    rw [extend]
    split
    next y =>
      obtain ⟨p,q⟩ := v (f u) ((w _).mpr (.inr rfl)) y
      let i : Fin n := ⟨f u,p⟩
      let j : Fin n := ⟨other a (f u),q⟩
      refine ⟨Union.join b i j,t.merge (by simpa using r) i j,?_,?_⟩
      · intro l m c k e
        rcases (w _).mp m with o|o
        · exact preserves (h l o c k e)
        have d : i = l := Fin.ext o
        have e' : j = k := Fin.ext ((congrArg (other a) o).trans e)
        rw [← d,← e']
        simp [Union.join]
      intro p z
      exact kept p (g p (fun i m => z i ((w _).mpr (.inl m))))
        (z i ((w _).mpr (.inr rfl)) y j rfl)
    next y =>
      refine ⟨b,t,?_,fun p z => g p (fun i m => z i ((w _).mpr (.inl m)))⟩
      intro i m e
      rcases (w _).mp m with o|o
      · exact h i o e
      exact False.elim (y (o.symm ▸ e))

end NR53.Reserve.Strand

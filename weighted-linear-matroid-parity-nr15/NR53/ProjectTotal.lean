import NR53.ProjectPlace
import NR53.ProjectIdentity
import NR53.ActivityBound

/-! Charge a temporary leading coordinate to a physical one on the same side. Only membership in the next true response space and exclusion of old growing active positions from auxiliary coordinates are needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}

namespace Look
variable (w : Look R x P)

section

include w
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
open Stages Phys Phys.Bands Activity
variable {M : Finset (Fin n)}

def fixedOld (i : Fin n) := w.guide.stage.level i = 2 ∧ w.guide.active i

def Spare (i : Fin n) (z : Fin n → F) :=
  z i ≠ 0 ∧ MonoRow w.dye (w.dye i) z ∧ ∀ j, j ≠ i → z j ≠ 0 → ¬w.fixedOld j

def feasibleHead (i : Fin n) :=
  ∃ z ∈ (startHubs w.peel.hubs (hopBack x).1.1).W univ
    (eqRow w.peel.family (hopBack x).1.1), w.Spare i z

def recruits (M : Finset (Fin n)) := M.filter (fun i => ¬w.guide.active i ∧ w.feasibleHead i)

omit w in
theorem Measures.equal {γ : Fin n → Bool} (t : Measures γ M)
    (l : i ∈ M) (a : γ j = γ i) : j ∈ M := by
  rcases t with rfl|rfl
  · exact mem_univ _
  · exact mem_filter.mpr ⟨mem_univ _,a.trans (mem_filter.mp l).2⟩

def issueSet (M : Finset (Fin n)) :=
  M.filter (fun i => v.guide.active i ∧ (¬w.guide.active i ∨
    (w.guide.stage.level i ≠ 2 ∧ v.guide.stage.level i = 2)))

include v
theorem recruits_sub (t : Measures w.dye M) :
    w.recruits M ⊆ w.issueSet v M ∪ (w.issueSet v M).image v.guide.point := by
  intro i h
  obtain ⟨a,p,z,m,b,r,g⟩ := mem_filter.mp h
  by_cases e : v.guide.active i
  · exact mem_union_left _ (mem_filter.mpr ⟨a,e,Or.inl p⟩)
  obtain ⟨_,_,j,d,s,f,u,k⟩ := v.guide.extra m b e
  refine mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨t.equal a (r j s),u,?_⟩,k⟩)
  by_cases l : w.guide.active j
  · exact Or.inr ⟨fun e => g _ d s ⟨e,l⟩,(v.guide.hot _).mpr f⟩
  · exact .inl l

theorem recruits_bound (t : Measures w.dye M) :
    #(w.recruits M) ≤ 2 * #(w.issueSet v M) :=
  (card_le_card (w.recruits_sub v t)).trans ((card_union_le _ _).trans
    ((Nat.add_le_add le_rfl card_image_le).trans_eq (two_mul _).symm))

end

/-! Charge either a new physical falling interval or the first transition to permanent expansion. Each of the latter events spends a separate one-time credit. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
open Stages Phys Phys.Bands Activity
variable {M : Finset (Fin n)}

def headFund (M : Finset (Fin n)) :=
  Activity.budget M w.guide.stage (evalAt n x.1.1.1.2) +
    #(M.filter fun i => w.guide.stage.level i ≠ 2)

theorem initial_fund (M : Finset (Fin n)) :
    incoming M (fun _ => False) x + w.headFund M ≤ 19 * #M := by
  rw [headFund,← Nat.add_assoc]
  exact (Nat.add_le_add w.first (card_filter_le _ _)).trans_eq (by ring)

theorem motion (i : Fin n) : moving x i ↔ w.guide.active i := by
  rw [moving,w.view.speed,w.guide.falls]

include v
theorem issue_le (M : Finset (Fin n)) :
    #(w.issueSet v M) + #(M.filter fun i => v.guide.stage.level i ≠ 2) ≤
      incoming M (moving x) (hopBack x) + #(M.filter fun i => w.guide.stage.level i ≠ 2) := by
  unfold issueSet incoming
  have d (f : Fin n → Prop) [DecidablePred f] :
      #(M.filter f) = ∑ i ∈ M, if f i then 1 else 0 := by
    rw [← sum_filter];simp
  rw [d,d,d,d,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have r := w.grows v i
  have a := w.motion i
  have b := v.motion i
  split_ifs <;> first | omega | tauto

theorem draw (t : Measures w.dye M) (o : Ordered n x) :
    #(w.issueSet v M) + v.headFund M ≤ w.headFund M := by
  have a := w.after_start o t v
  have b := w.issue_le v M
  unfold headFund
  omega

theorem inserted_sub (M : Finset (Fin n)) :
    (M.filter fun i => ¬w.fixedOld i ∧ v.fixedOld i) ⊆ w.issueSet v M := by
  intro i p
  obtain ⟨a,x,y,u⟩ := mem_filter.mp p
  exact mem_filter.mpr ⟨a,u,by unfold fixedOld at x;tauto⟩

end

end Look

/-! A side-specific bound over every positive interval of a long move, in terms of the actual velocity and type fields. The axis set is counted once at the initial instant. -/
section
open Stages Phys Phys.Bands Activity
variable {M : Finset (Fin n)} {k : ℕ}

def heating (x : Cabinet F) (i : Fin n) := wideAt (contact x) i.val = true
def freshSet (M : Finset (Fin n)) (x : Cabinet F) :=
  M.filter fun i => moving (hopBack x) i ∧ (¬moving x i ∨ (¬heating x i ∧ heating (hopBack x) i))

def freshTotal (M : Finset (Fin n)) (x : Cabinet F) : ℕ → ℕ
  | 0 => 0
  | k+1 => if leftTime x = 0 ∨ leftTime (hopBack x) = 0 then 0 else
    #(freshSet M x) + freshTotal M (hopBack x) k

namespace Look
variable (w : Look R x P)
include w

theorem grows_iff (i : Fin n) : heating x i ↔ w.guide.stage.level i = 2 :=
  (w.view.full i).trans (w.guide.hot i).symm

theorem fresh_set (v : Look w.peel.hubs (hopBack x) w.peel.parts) :
    freshSet M x = w.issueSet v M := by
  ext i
  simp only [freshSet,issueSet,mem_filter,w.motion,v.motion,w.grows_iff,v.grows_iff]

theorem fresh_cap (t : Measures w.dye M) (o : Ordered n x) (k : ℕ) :
    freshTotal M x k ≤ w.headFund M := by
  induction k generalizing U H D R P x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [freshTotal]
    split
    · exact Nat.zero_le _
    next e =>
      obtain ⟨v⟩ := w.next.inspect (Nat.pos_of_ne_zero (not_or.mp e).2)
      rw [w.fresh_set v]
      exact (Nat.add_le_add le_rfl (ih v t (o.hop w))).trans (w.draw v t o)

end Look

theorem Stacked.issues (d : Stacked R x P) (o : Ordered n x) (k : ℕ) :
    freshTotal (small n x.1.1.1.1.1.2) x k ≤ 19*x.1.1.1.1.1.2 ∧
    freshTotal (univ : Finset (Fin n)) x k ≤ 19*n := by
  by_cases h : leftTime x = 0
  · cases k <;> simp [freshTotal,h]
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  obtain ⟨w⟩ := d.inspect (Nat.pos_of_ne_zero h)
  have a (M) (t : Look.Measures w.dye M) : freshTotal M x k ≤ 19 * #M :=
    (w.fresh_cap t o k).trans ((Nat.le_add_left _ _).trans (w.initial_fund M))
  constructor
  · have r : Look.Measures w.dye (small n x.1.1.1.1.1.2) := by
      right;ext i;simp [Look.dye,side]
    simpa only [small_card d.root.data.bound] using a _ r
  · simpa only [card_univ,Fintype.card_fin] using a univ (.inl rfl)

end

end NR53.Front

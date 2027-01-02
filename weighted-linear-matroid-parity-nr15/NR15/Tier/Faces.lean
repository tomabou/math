import NR15.Tier.OddTiers
import NR15.Tier.FullProfile
import NR15.Tier.Spread

/-! The real pairs form an O3 instance with no copied legs.
The numbering is the existing local order, black coordinates first. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Skew Sum Finset Matrix NR15.Tier.Ordinary
variable {F : Type} [Field F] [DecidableEq F] (x : Hand F)

def tone (x : Hand F) := decide (0 < (enumerate (fun i => decide (needle x i ≠ 0)) (rows x)).1)
def indices (x : Hand F) := tab 0 (2*pairs x) id
def scene (x : Hand F) : Builder.Input F :=
  ((rows x,pairs x,tone x),(indices x,grid x),needle x,needle x,fun _ => 0)

abbrev Dark := Fin (rows x)
abbrev Pale := Fin (2*pairs x-rows x)
abbrev Side := Dark x ⊕ Pale x

theorem extent : rows x ≤ 2*pairs x := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

def face : Side x ≃ Axis x :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (extent x)))).trans (number x).symm

def address (i : Side x) := (number x (face x i)).val

theorem address_left (i : Dark x) : address x (inl i) = i.val := by
  simp [address,face]

theorem address_right (i : Pale x) : address x (inr i) = rows x + i.val := by
  simp [address,face]

theorem address_back (i : Axis x) :
    address x ((face x).symm i) = (number x i).val := by simp [address]

theorem left_selected (i : Dark x) : (face x (inl i)).1 ∈ selected x :=
  ((order x).front _ _).mp ((address_left x i).trans_lt i.isLt)

theorem right_unselected (i : Pale x) : (face x (inr i)).1 ∉ selected x := by
  intro h
  have u : address x (inr i) < rows x := ((order x).front _ _).mpr h
  rw [address_right] at u
  omega

theorem loc_number (i : Axis x) :
    Builder.locY (scene x) i = (number x i).val := by
  cases i with | mk i b => cases b <;> rfl

theorem numbered : Builder.Numbers (scene x) (W:=Pale x) (face x).symm (address x) (indices x) := by
  refine ⟨fun i j k => (face x).injective ((number x).injective (Fin.ext k)),address_left x,?_⟩
  intro i j t
  exact (tab_in 0 id (Builder.locY_lt (scene x) i)).trans ((loc_number x i).trans ((address_back x i).symm.trans (congrArg (address x) t)))

theorem stars : Builder.Stars (scene x) (W:=Pale x) (face x).symm := by
  refine ⟨fun i j h => ?_,fun i j h => ?_⟩
  · have u := (face x).symm.injective h
    exact Bool.false_ne_true (Prod.mk.inj u).2.symm
  rw [(Prod.mk.inj ((face x).symm.injective h)).1]

abbrev probeAt := column x ∘ face x

theorem visible : tone x = true ↔ ∃ i : Dark x, probeAt x (inl i) ≠ 0 := by
  let t := enumerate (fun i => decide (needle x i ≠ 0)) (rows x)
  have u := enumerate_spec (fun i => decide (needle x i ≠ 0)) (rows x)
  rw [tone,decide_eq_true_eq]
  have e (i : Dark x) : probeAt x (inl i) = needle x i.val :=
    congrArg (needle x) (address_left x i)
  constructor
  · intro h
    obtain ⟨a,b⟩ := u.valid 0 h
    exact ⟨⟨t.2 0,a⟩,by rw [e];exact of_decide_eq_true b⟩
  rintro ⟨i,b⟩
  rw [e] at b
  obtain ⟨j,v,_⟩ := u.all _ i.isLt (decide_eq_true b)
  exact lt_of_le_of_lt (Nat.zero_le _) v

variable {x} {Z : Chart.Form F (pairs x)}
theorem Positive.one_tone (p : Positive x Z) :
    MonoTrial (Builder.white (scene x)) (probeAt x) := by
  constructor
  · intro h i
    by_contra u
    exact Bool.false_ne_true (h.symm.trans ((visible x).mpr ⟨i,u⟩))
  intro h i
  obtain ⟨b,d⟩ := p.mono
  obtain ⟨j,r⟩ := (visible x).mp h
  by_contra l
  exact right_unselected x i ((d _ l).mpr ((d _ r).mp (left_selected x j)))

end NR15.Tier.Deal

import NR15.Tier.Signed
import NR15.Tier.Frame

/-! The extra ordinary pair is selected exactly in the white case. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum Exterior
variable {F : Type} [Field F] {x : Input F}

def trialPad (x : Input F) : Padding (P x) (Option (P x)) where
  f := some
  fixed := if white x then {none} else ∅
  inj := Option.some_injective _
  disj _ := by split <;> simp

theorem trial_some (T : Labels x) (j : P x) :
    some j ∈ (trialPad x).lift T ↔ j ∈ T := (trialPad x).mem_lift T j

theorem trial_none (T : Labels x) : none ∈ (trialPad x).lift T ↔ white x = true := by
  simp [Padding.lift,trialPad]
  split <;> simp_all

abbrev Parts (T : Labels x) := Sel (oldSet T) (white x = true) (Legs T)

def part (T : Labels x) : Parts T → Option (P x) × Bool
  | inl (i,c) => (some (initialPair x i.val),c)
  | inr (inl (_,c)) => (none,c)
  | inr (inr (j,c)) => (some (candidatePair x j.val),c)

def idSite (x : Input F) := Equiv.ofBijective (place x) (place_bij x)

def partAxis (x : Input F) : Option (P x) × Bool → Axes (B x) (Y x)
  | (none,false) => inl (extra (B x))
  | (none,true) => inr none
  | (some i,b) => swapAxes (white x) (some ((idSite x).symm (i,b)))

theorem part_copy (T : Labels x) :
    partAxis x ∘ part T = copies (oldSet T) (white x) (indexLeg T) := by
  have a (c : Site x) : (idSite x).symm (place x c) = c := (idSite x).symm_apply_apply c
  funext y
  rcases y with (⟨i,b⟩|⟨u,b⟩|⟨j,b⟩)
  · cases b
    · change swapAxes (white x) (some ((idSite x).symm (place x (inl (inl i.val))))) = _
      rw [a]
      rfl
    · change swapAxes (white x) (some ((idSite x).symm (place x (inl (inr i.val))))) = _
      rw [a]
      rfl
  · cases b <;> rfl
  · change swapAxes (white x) (some ((idSite x).symm (place x (inr (j.val,b))))) = _
    rw [a]
    rfl

theorem part_names (T : Labels x) : Names ((trialPad x).lift T) (part T) := by
  constructor
  · have a : Function.Injective (partAxis x ∘ part T) := by
      rw [part_copy]
      exact copies_inj (indexLeg_inj T)
    exact Function.Injective.of_comp a
  · intro i b
    constructor
    · rintro ⟨(⟨j,t⟩|⟨u,t⟩|⟨k,t⟩),e⟩
      · have h : some (initialPair x j.val) = i := congrArg Prod.fst e
        rw [← h,trial_some]
        exact j.property
      · have h : none = i := congrArg Prod.fst e
        rw [← h,trial_none]
        exact u.property
      · have h : some (candidatePair x k.val) = i := congrArg Prod.fst e
        rw [← h,trial_some]
        exact k.property
    · intro hi
      cases i with
      | none => exact ⟨inr (inl (⟨(),(trial_none T).mp hi⟩,b)),rfl⟩
      | some j =>
        rw [trial_some] at hi
        rcases pair_cases x j with ⟨i,rfl⟩|⟨k,rfl⟩
        · exact ⟨inl (⟨i,hi⟩,b),rfl⟩
        · exact ⟨inr (inr (⟨k,hi⟩,b)),rfl⟩

end NR15.Tier.Builder

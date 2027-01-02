import NR15.Tier.Frame
import NR53.BiForm

/-!
Transfer between the pair-number convention of the price implementation
and the two colors used by the odd reduction.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum NR53.Skew
variable {F : Type} [Field F] (x : Input F)

abbrev Positions := P x × Bool

def fieldAt (j : Positions x) : F := test x (2 * j.1.val + NR53.leg j.2)

def switched (T : Labels x) : Set (Option (Positions x)) :=
  {p | match p with
    | none => True
    | some j => if j.1 ∈ seedSet x then j.1 ∉ T else j.1 ∈ T}

def onPairs : Option (Site x) → Option (Positions x) := Option.map (place x)

theorem onPairs_bij : Function.Bijective (onPairs x) := by
  refine ⟨Option.map_injective (place_bij x).1,?_⟩
  rintro (_|p)
  · exact ⟨none,rfl⟩
  · obtain ⟨i,rfl⟩ := (place_bij x).2 p
    exact ⟨some i,rfl⟩

theorem leg_range (T : Labels x) (j : Fin (count x)) (c : Bool) :
    (j,c) ∈ Set.range (indexLeg T) ↔ candidatePair x j ∈ T := by
  constructor
  · rintro ⟨⟨k,d⟩,h⟩
    have e : k.val = j := congrArg (fun i : Y x => i.1) h
    rw [← e]
    exact k.property
  · exact fun h => ⟨(⟨j,h⟩,c),rfl⟩

theorem old_seed (i : B x) : initialPair x i ∈ seedSet x := (mem_seed _ _).mpr i.isLt

theorem new_seed (j : Fin (count x)) : candidatePair x j ∉ seedSet x :=
  fun h => (Nat.not_lt.mpr (Nat.le_add_right _ _)) ((mem_seed _ _).mp h)

theorem mask_iff (T : Labels x) (i : Option (Site x)) :
    onPairs x i ∈ switched x T ↔ i ∈ mask T := by
  rcases i with _|((b|b)|⟨j,c⟩)
  · rfl
  · simp [onPairs,switched, mask,toggles,place,old_seed,oldSet]
  · simp [onPairs,switched, mask,toggles,place,old_seed,oldSet]
  · change (if candidatePair x j ∈ seedSet x then candidatePair x j ∉ T
      else candidatePair x j ∈ T) ↔ (j,c) ∈ Set.range (indexLeg T)
    rw [ite_eq_right (new_seed x j), leg_range]

theorem mask_image (T : Labels x) : onPairs x '' mask T = switched x T := by
  ext i
  obtain ⟨j,rfl⟩ := (onPairs_bij x).2 i
  rw [mask_iff]
  constructor
  · rintro ⟨k,hk,e⟩
    exact ((onPairs_bij x).1 e) ▸ hk
  · intro h
    exact ⟨j,h,rfl⟩

theorem probe_physical : fieldAt x ∘ place x = probe x := by
  funext i
  simp [fieldAt, probe, leg_val]

def Physical (A : Matrix (Positions x) (Positions x) F) : Prop :=
  A.submatrix (place x) (place x) = biForm (contactMatrix x)

variable {x} {A : Matrix (Positions x) (Positions x) F}

theorem Physical.border_eq (h : Physical x A) :
    (border A (fieldAt x)).submatrix (onPairs x) (onPairs x) =
      border (bipartite (contactMatrix x)) (probe x) := by
  ext i j
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · exact congrFun (probe_physical x) _
  · exact congrArg Neg.neg (congrFun (probe_physical x) _)
  · exact congrFun (congrFun h i) j

theorem Physical.kernel (h : Physical x A) (T : Labels x) :
    OnKernel (Model x T) (padded (border A (fieldAt x)) (switched x T))
      (gather F (onPairs x)) (lookup F (onPairs x)) := by
  have k := padded_submatrix (border A (fieldAt x)) (onPairs_bij x).1 (mask T)
  rw [h.border_eq, mask_image] at k
  exact k

theorem Physical.model (h : Physical x A) (T : Labels x)
    {z : Option (Positions x) → F}
    (r : Response F (padded (border A (fieldAt x)) (switched x T)) z) :
    Response F (Model x T) (lookup F (onPairs x) z) :=
  (h.kernel T).symm.transport r

theorem onPairs_left (v : Option (Positions x) → F) :
    gather F (onPairs x) (lookup F (onPairs x) v) = v :=
  gather_pull (onPairs_bij x).1 v (fun i n => False.elim (n ((onPairs_bij x).2 i)))

end NR15.Tier.Builder

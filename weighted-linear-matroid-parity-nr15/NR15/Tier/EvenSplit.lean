import NR15.Tier.EvenAxis

/-! Decomposing a selection into retained initial pairs and candidates. -/
set_option autoImplicit false
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum
variable {F : Type} [Field F] {x : Input F}
  (J : Selection (even x).pairs)

def oldSet : Set (B x) := {i | initialPair x i ∈ J}
def newSet : Set (Fin (count x)) := {j | candidatePair x j ∈ J}
abbrev Legs := ↥(newSet J) × Bool

def indexLeg (y : Legs J) : Y x := (y.1.val,y.2)

theorem indexLeg_inj : Function.Injective (indexLeg J) := by
  intro i j h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun p : Y x => p.2) h)

def column : Sel (oldSet J) False (Legs J) → ↥J × Bool
  | inl (i,t) => (⟨initialPair x i.val,i.property⟩,t)
  | inr (inl (u,_)) => False.elim u.property
  | inr (inr (j,t)) => (⟨candidatePair x j.val,j.property⟩,t)

theorem column_bij : Function.Bijective (column J) := by
  constructor
  · rintro (⟨i,t⟩|⟨u,d⟩|⟨k,t⟩) (⟨j,v⟩|⟨p,d⟩|⟨l,v⟩) h
    · have a : i.val.val = j.val.val := congrArg (fun q : ↥J × Bool => q.1.val.val) h
      exact congrArg inl (Prod.ext (Subtype.ext (Fin.ext a)) (congrArg (fun p : ↥J × Bool => p.2) h))
    · exact False.elim p.property
    · have a : i.val.val = black x+l.val.val := congrArg (fun q : ↥J × Bool => q.1.val.val) h
      omega
    · exact False.elim u.property
    · exact False.elim u.property
    · exact False.elim u.property
    · have a : black x+k.val.val = j.val.val := congrArg (fun q : ↥J × Bool => q.1.val.val) h
      omega
    · exact False.elim p.property
    · have a : black x+k.val.val = black x+l.val.val :=
        congrArg (fun q : ↥J × Bool => q.1.val.val) h
      exact congrArg (fun p => inr (inr p))
        (Prod.ext (Subtype.ext (Fin.ext (Nat.add_left_cancel a))) (congrArg (fun p : ↥J × Bool => p.2) h))
  · rintro ⟨⟨j,hj⟩,v⟩
    rcases pair_cases x j with ⟨i,rfl⟩|⟨k,rfl⟩
    · exact ⟨inl (⟨i,hj⟩,v),rfl⟩
    · exact ⟨inr (inr (⟨k,hj⟩,v)),rfl⟩

theorem seed_of_empty (ho : oldSet J = Set.univ) (hn : IsEmpty (Legs J)) :
    J = seedSet x := by
  ext j
  rw [mem_seed]
  rcases pair_cases x j with ⟨i,rfl⟩|⟨k,rfl⟩
  · have h : i ∈ oldSet J := ho.symm ▸ Set.mem_univ i
    exact iff_of_true h i.isLt
  · exact iff_of_false (fun h => hn.false (⟨k,h⟩,true)) (Nat.not_lt.mpr (Nat.le_add_right _ _))

end NR15.Tier.Builder

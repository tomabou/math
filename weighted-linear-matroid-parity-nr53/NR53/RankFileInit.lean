import NR53.RankFileRead

/-! Reserve a right-end marker. Its cost is the very first insertion, charged to the same potential. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}

def init (H : ℕ) : Book :=
  ((insertAt H start 0 0 noneOn,1),fun _ => 0,fun _ => 0)
def initFee (H : ℕ) := effort H start 0

theorem empty (H : ℕ) (σ : Fin n → Bool) (ρ : Fin n → ℕ) :
    ∃ S, Shows H S (init H) σ ∅ ρ ∧ initFee H + prepay H S ≤ perInsert H := by
  obtain ⟨T,m,_,y⟩ := (Holds.start H).insert (by simpa using limit_pos H)
    (a:=0) (by positivity) (u:=0) (by simp) noneOn
  have q : range 1 = insert 0 (∅ : Finset ℕ) := by simp
  refine ⟨T,⟨Nat.succ_pos 0,?_,by simp,by simp,by simp,by simp⟩,?_⟩
  · simpa [subsetAt,init,q,plusOne,noneOn] using m
  simpa [initFee,prepay] using y

end NR53.OrderTree.Log

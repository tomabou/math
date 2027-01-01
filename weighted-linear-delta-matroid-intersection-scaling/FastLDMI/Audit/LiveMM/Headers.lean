import FastLDMI.Audit.LiveMM.Product
import FastLDMI.Audit.Field.Clip

/-! Counter evaluation with an actual length header for checked accesses. -/

namespace FastLDMI.Audit.LiveMM
open MM MM.Program

variable {F A B : Type} [Field F] {m n k a b c r h : ℕ}

def checkedRead (d : Bound m) (p : Program F A (Fin m → B)) (i : Program F A (Fin n))
    (q : Program F A B) (x : A) : Result B :=
  let u := localRun (p.pair (i.pair q)) x
  let b := u.value.2.1
  let y := if h : b.val < d.length then u.value.1 ⟨b.val,d.correct ▸ h⟩ else u.value.2.2
  ⟨y,u.cost+1+1+1+1⟩

theorem checkedRead_exact (d : Bound m) (p : Program F A (Fin m → B))
    (i : Program F A (Fin n)) (q : Program F A B) (x : A) :
    checkedRead d p i q x = localRun (p.safe i q) x := by
  rw [localRun_eq,← FieldCheck.checked_exact d]
  simp only [checkedRead,localRun_eq,FieldCheck.checked]

theorem headers (s : Seed) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    let d := Dimensions.build s.a s.b s.c s.base s.base_ge N
    let p := full (F := F) s.tables m n k d.value.height
    FieldCheck.supplied (FieldCheck.heads m n k d.value.stack s.rank)
      (FieldCheck.alphabet s.a s.b s.c s.rank) p ∧
    multiply s N X Y =
      (let r := localRun p (d.value.stack,(X,Y))
       ⟨r.value,d.cost+1+2+r.cost⟩) := by
  dsimp only
  refine ⟨FieldCheck.full_ok _ _,?_⟩
  rw [multiply_exact,localRun_eq]
  rfl

end FastLDMI.Audit.LiveMM

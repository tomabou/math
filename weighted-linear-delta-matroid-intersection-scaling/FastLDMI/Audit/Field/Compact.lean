import FastLDMI.Audit.Field.Counter
import FastLDMI.Audit.Field.Selected

/-! Recover the exact compacted result and pivot time from a counter. -/
namespace FastLDMI.Audit.FieldCheck.Counter
open MM MM.Schur

variable {F : Type} [Field F] [DecidableEq F] {z : F → Bool} {m : ℕ}

def initial (m : ℕ) : Bucket m := ⟨[],⟨0,rfl⟩⟩

theorem same {x y : Bucket m} (e : x.items = y.items) : x = y := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  change i = j at e
  subst j
  rw [a.eq_given,b.eq_given]

theorem gather_exact (b : Flags m) :
    let a := gatherDown b m le_rfl (initial m)
    let u := gather b (List.finRange m)
    a.value = u.value ∧ a.cost + 4 = 1 + u.cost := by
  dsimp only
  obtain ⟨e,t⟩ := gather_spec b le_rfl (initial m)
  obtain ⟨f,w⟩ := Schur.gather_spec b (List.finRange m)
  refine ⟨same ?_,?_⟩
  · simpa only [order_all,initial,List.append_nil,f] using e
  · rw [List.length_finRange] at w
    omega

def compactBy (b : Flags m) : Result (Selection m) :=
  let a := gatherDown b m le_rfl (initial m)
  let r := freeze a.value
  ⟨r.value,1+4+a.cost+1+r.cost⟩

theorem compact_exact (b : Flags m) : compactBy b = compact b := by
  obtain ⟨e,t⟩ := gather_exact b
  simp only [compactBy,compact,e]
  congr 1
  omega

def invoke (z : F → Bool) (s : Seed) (d : Bank) (x : Sq F m)
    (a : Result (Selection m)) (e : a.value.size ≤ m) : Result (Bool × Sq F m) :=
  let y := steps z s d (selected e) (x,a.value.index)
  ⟨y.value,a.cost+1+2+2+1+y.cost⟩

private theorem invoke_same (z : F → Bool) (s : Seed) (d : Bank) (x : Sq F m)
    {a a' : Result (Selection m)} (e : a.value.size ≤ m) (e' : a'.value.size ≤ m)
    (u : a = a') : invoke z s d x a e = invoke z s d x a' e' := by
  cases u
  rfl

def run (z : F → Bool) (s : Seed) (d : Bank) (b : Flags m) (x : Sq F m) :
    Result (Bool × Sq F m) :=
  let a := compactBy b
  have e : a.value.size ≤ m := by
    dsimp only [a]
    rw [compact_exact]
    exact (compact_chosen b).le
  invoke z s d x a e

theorem run_exact (u : ∀ x, z x = true ↔ x = 0) (s : Seed)
    (d : Bank) (b : Flags m) (x : Sq F m) : run z s d b x = compressed s d b x := by
  rw [← compressed_exact u]
  exact invoke_same z s d x _ (compact_chosen b).le (compact_exact b)

end FastLDMI.Audit.FieldCheck.Counter

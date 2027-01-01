import PfaffianRecognition.Recognition
import PfaffianRecognition.Sign

/-!
# The decision problem on edge lists

The vertex set is explicitly given. An invalid list (loops, reversed
endpoint order, repeated edges) is rejected. This makes the result a
decision language without a promise on the supplied array of pairs.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian

variable {n m g : ℕ} {F : Type} [Field F] {G : Graph n m}
  {t : Plan} {out : Option (Direction m)}

def malformed (G : Graph n m) (p : Fin m × Fin m) : Bool :=
  decide (¬ (G p.1).1 < (G p.1).2 ∨ (G p.1 = G p.2 ∧ p.1 ≠ p.2))

def checkList (G : Graph n m) : Bool :=
  (pick (malformed G)).elim true (fun _ => false)

theorem checkList_iff : checkList G = true ↔ Simple G := by
  have e : checkList G = true ↔ pick (malformed G) = none := by
    unfold checkList
    cases pick (malformed G) <;> simp
  rw [e,pick_none]
  constructor
  · intro h
    constructor
    · intro i
      by_contra b
      exact h (i,i) (decide_eq_true (Or.inl b))
    · intro i j a
      by_contra b
      exact h (i,j) (decide_eq_true (Or.inr ⟨a,b⟩))
  · intro h p a
    simp only [malformed,decide_eq_true_eq] at a
    exact a.elim (fun q => q (h.ordered _)) (fun q => q.2 (h.unique q.1))

def answer (t : Plan) (G : Graph n m) (grid : Fin g → F) : Option (Direction m) :=
  if checkList G then solve t G grid else none

/-- Membership expressed with ordinary integer permutation signs. -/
def Yes (G : Graph n m) : Prop := ∃ h : Simple G, ∃ b, EqualSigns h b

def Spec (G : Graph n m) (out : Option (Direction m)) : Prop :=
  (out.isSome = true ↔ Yes G) ∧
  ∀ b, out = some b → ∃ h : Simple G, EqualSigns h b

theorem yes_iff (h : Simple G) : Yes G ↔ Recognizable G :=
  ⟨fun ⟨a,t⟩ => (recognition_iff_signs a).mpr t,
    fun t => ⟨h,(recognition_iff_signs h).mp t⟩⟩

theorem answer_correct [Infinite F] [CharP F 2] (cfg : t.Sound)
    (G : Graph n m) {grid : Fin (width t m) → F} (inj : Function.Injective grid) :
    Spec G (answer t G grid) := by
  unfold answer
  split
  · rename_i a
    have h := checkList_iff.mp a
    have r := solve_correct cfg h inj
    exact ⟨r.isSome.trans (yes_iff h).symm,
      fun b e => ⟨h,(pfaffian_iff_signs h b).mp (r.2 b e)⟩⟩
  · rename_i a
    have q : ¬Yes G := fun ⟨h,_⟩ => a (checkList_iff.mpr h)
    simp [Spec,q]

end Pfaffian

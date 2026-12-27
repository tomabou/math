import ModelMachine

/-!
# Height measurement leaves execution unchanged

Changing the auxiliary height function can affect the peak field of an
execution. All intermediate return values, branch choices, and operation
counts are independent of this measurement.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank

namespace Outcome
variable {X Y ι κ : Type}

private def Agree (u v : Outcome X) : Prop := u.value = v.value ∧ u.steps = v.steps

private theorem sameFollow {u u' : Outcome X} {v v' : Outcome Y}
    (hu : Agree u u') (hv : Agree v v') : Agree (u.follow v) (u'.follow v') :=
  ⟨hv.1, congrArg₂ Nat.add hu.2 hv.2⟩

private theorem samePay {u v : Outcome X} {a : ℕ} (h : Agree u v) :
    Agree (u.pay a) (v.pay a) :=
  ⟨h.1, congrArg (· + a) h.2⟩

private theorem sameLoop {a b : Outcome Y} {f g : Y → Outcome Y}
    (init : Agree a b) (body : ∀ y, Agree (f y) (g y)) (n : ℕ) :
    Agree (loop a f n) (loop b g n) := by
  induction n with
  | zero => exact samePay init
  | succ i ih =>
    simp only [loop]
    apply samePay
    apply sameFollow ih
    rw [ih.1]
    exact body _

private theorem sameFold {a b : Outcome Y} {f g : ι → Outcome Y}
    {s t : Y × Y → Outcome Y} (init : Agree a b) (body : ∀ i, Agree (f i) (g i))
    (join : ∀ p, Agree (s p) (t p)) (w : ℕ) (l : List ι) :
    Agree (fold a f s w l) (fold b g t w l) := by
  induction l with
  | nil => exact init
  | cons i l ih =>
    simp only [fold]
    apply samePay
    apply sameFollow (sameFollow (body i) ih)
    rw [(body i).1, ih.1]
    exact join _

private theorem sameSeek {f g : ι → Outcome (Option Y)} (body : ∀ i, Agree (f i) (g i))
    (w : ℕ) (l : List ι) : Agree (seek f w l) (seek g w l) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    constructor
    · simp only [seek, (body i).1, ih.1]
    · simp only [seek, (body i).2, ih.2]

variable [Fintype ι] [Index ι]

private theorem sameTable {f g : ι → Outcome Y} (body : ∀ i, Agree (f i) (g i)) :
    Agree (table f) (table g) := by
  refine ⟨funext (fun i => (body i).1),?_⟩
  simp only [table]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [(body i).2]

private theorem sameMatrix [Fintype κ] [Index κ] {f g : ι × κ → Outcome Y}
    (body : ∀ i, Agree (f i) (g i)) : Agree (matrix f) (matrix g) := by
  have h := sameTable body
  exact ⟨congrArg (fun v : ι × κ → Y => Matrix.of fun i j => v (i,j)) h.1, h.2⟩

end Outcome

open Outcome

/-- The interpreter reports the same value and the same elementary step count
for every choice of height function. -/
theorem Code.erase {F X Y : Type} [Field F] (h h' : Height F) (p : Code F X Y) (x : X) :
    (@Code.run F _ h X Y p x).value = (@Code.run F _ h' X Y p x).value ∧
    (@Code.run F _ h X Y p x).steps = (@Code.run F _ h' X Y p x).steps := by
  change Agree (@Code.run F _ h X Y p x) (@Code.run F _ h' X Y p x)
  induction p with
  | closed _ ih => exact ih ()
  | seq _ _ a b =>
    simp only [Code.run]
    apply sameFollow (a x)
    rw [(a x).1]
    exact b _
  | two _ _ _ a b c =>
    simp only [Code.run]
    apply sameFollow (sameFollow (a x) (b x))
    rw [(a x).1, (b x).1]
    exact c _
  | three _ _ _ _ a b c d =>
    simp only [Code.run]
    apply sameFollow (sameFollow (sameFollow (a x) (b x)) (c x))
    rw [(a x).1, (b x).1, (c x).1]
    exact d _
  | branch _ _ _ a b c =>
    simp only [Code.run]
    apply samePay
    apply sameFollow (a x)
    rw [(a x).1]
    split
    · exact b x
    · exact c x
  | optCase cond _ _ a b c =>
    simp only [Code.run]
    apply samePay
    apply sameFollow (a x)
    rw [(a x).1]
    cases (@Code.run _ _ h' _ _ cond x).value with
    | none => exact b x
    | some y => exact c (x,y)
  | tab _ ih => exact sameTable (fun i => ih (x,i))
  | mat _ ih => exact sameMatrix (fun i => ih (x,i))
  | scan _ ih => exact sameSeek (fun i => ih (x,i)) _ _
  | fold _ _ _ a b c => exact sameFold (a ()) (fun i => b (x,i)) c _ _
  | loop n _ _ a b => exact sameLoop (a x) (fun y => b (x,y)) n
  | _ => exact ⟨rfl,rfl⟩

end BoundedRank

import NR15.Ridge.Create

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ridge

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}

def crest (w : Look A z P) : Deck F n := ⟨w.guide.stage.pin,w.stored⟩

def swell (w : Look A z P) := add (Recording.newFrame w.guide)

theorem start_pin (w : Look A z P) : (deck n z).pin = Wedge.home A :=
  (Phys.printed w.state.root.data).1

theorem rise (w : Look A z P) (t : Recording.newFrame w.guide i) :
    Raised (deck n z) (crest w) i ∧ coeff (crest w) 0 i = w.guide.coeff i := by
  have e : w.stored i = Pile.add (piles n z i) (elapsed z) (Wedge.home A i).val
      (w.guide.coeff i) (printed z) i.val := Recording.push_at w.guide _ t
  have p : (crest w).pole i = _ := e
  constructor
  · refine ⟨?_,?_,?_⟩
    · rw [p]; exact Pile.previous ..
    · rw [p,Pile.top_add,start_pin w]
    unfold high
    rw [p]; exact Nat.succ_pos _
  change (Pile.top ((crest w).pole i)).2.2.1 = _
  rw [p,Pile.top_add]

theorem stay (w : Look A z P) (t : ¬ Recording.newFrame w.guide i) :
    Still (deck n z) (crest w) i ∧ w.guide.coeff i = 0 := by
  have l : ¬(w.guide.stage.level (w.guide.stage.pin i) = 2 ∧
      ¬Save.Fused w.guide (w.guide.toHead i)) := by
    rw [w.guide.stage.common]; exact t
  have c := Recording.old w.guide (w.guide.toHead i) l i rfl
  refine ⟨⟨?_,?_⟩,c.2⟩
  · rw [start_pin w]; exact c.1.symm
  change (Save.record w.guide _ _ _ i).2 = _
  rw [Save.record]
  split
  · rfl
  next e =>
    have u : w.guide.stage.level i ≠ 2 := fun q => t ⟨q,e⟩
    rw [Save.update,ite_eq_right u]
    split <;> rfl

theorem common (w : Look A z P) (p : (crest w).pin i = (crest w).pin j) :
    Recording.newFrame w.guide i ↔ Recording.newFrame w.guide j := by
  have a : w.guide.toHead i = w.guide.toHead j := Subtype.ext p
  change w.guide.stage.pin i = w.guide.stage.pin j at p
  rw [Recording.newFrame,Recording.newFrame,← w.guide.stage.common i,p,w.guide.stage.common j,a]

theorem upward (w : Look A z P) (v : ∀ i, TrueDepth (piles n z i)) :
    Bump (deck n z) (crest w) (swell w) := by
  refine create _ (aligned w.state v) (fun i j => common w)
    ?_ (fun _ t => (rise w t).1) (fun _ t => (stay w t).1)
  intro i
  rw [start_pin w]
  exact w.guide.together (A.own (A.ofAxis i))


end NR15.Ridge

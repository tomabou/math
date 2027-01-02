import NR15.Ridge.Rise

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

theorem pull (w : Look A z P) (x : Fin n → F) :
    Sends (crest w) (swell w) x (slide w.guide *ᵥ x) := by
  rw [slide_vector]
  intro i
  have e : w.guide.pullRow x i + w.guide.coeff i * w.guide.pullRow x (w.guide.stage.pin i) =
      x i := by
    rw [Guide.pullRow,Guide.pullRow,← smul_eq_mul,← dotProduct_smul,← dotProduct_add,
      w.guide.undo,dot_axis]
  rw [swell,add]
  split
  next t =>
    simp only [lower,(rise w t).2]
    exact e
  next t =>
    rw [(stay w t).2,zero_mul,add_zero] at e
    exact e

def release (w : Look A z P) (i : Fin n) := w.opening (w.parts.ofAxis i)
def fall (w : Look A z P) := add (release w)

theorem end_pin (w : Look A z P) : (deck n (hopBack z)).pin = w.peel.pin :=
  (Phys.printed w.next.root.data).1

theorem end_pile (w : Look A z P) : (deck n (hopBack z)).pole = w.peel.pile :=
  StepView.newpile w

theorem open_yes (w : Look A z P) (h : release w i) :
    Raised (deck n (hopBack z)) (crest w) i ∧ coeff (crest w) 0 i = w.peel.coeff i := by
  have g := ((w.peel.valid _).popped h).points
  refine ⟨⟨?_,?_,g.exists_at _ rfl⟩,g.coeff _ rfl⟩
  · unfold release at h; rw [end_pile w,Peel.pile,ite_eq_left h]
    exact Pile.Same.refl _
  rw [end_pin w];exact g.head _ rfl

theorem open_no (w : Look A z P) (h : ¬ release w i) :
    Still (deck n (hopBack z)) (crest w) i ∧ w.peel.coeff i = 0 := by
  have e := (w.peel.valid _).stays h
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [end_pin w,Peel.pin,e];rfl
  · unfold release at h; rw [end_pile w,Peel.pile,ite_eq_right h]; rfl
  rw [Peel.coeff,e]; rfl

theorem down (w : Look A z P) (v : ∀ i, TrueDepth (piles n z i)) :
    Bump (deck n (hopBack z)) (crest w) (fall w) := by
  refine create _ (aligned w.next (StepView.next_depth w v))
    ?_ ?_ (fun _ h => (open_yes w h).1) (fun _ h => (open_no w h).1)
  · intro i j h
    have m : w.parts.ofAxis i = w.parts.ofAxis j := Subtype.ext h
    rw [release,release,m]
  intro i
  rw [end_pin w]
  exact congrArg Subtype.val (w.peel.parent i)


end NR15.Ridge

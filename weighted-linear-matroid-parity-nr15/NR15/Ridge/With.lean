import NR15.Ridge.Trail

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
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}

theorem Trail.low_reverse (h : Trail a b L₁) (i : Fin n) : low a i (reverse L₁) = low b i L₁ := by
  induction h with
  | nil => rfl
  | @cons _ r L e t ih =>
    rw [reverse,List.reverse_cons,List.map_append]
    have y : Trail r.right r.left [r.rev] := .cons (r:=r.rev) e.reverse (.nil e.up.base)
    change low r.left i (reverse L ++ [r.rev]) = _
    rw [t.rev.low_append y,ih]
    simp only [low,Stroke.rev]
    rw [← min_assoc,min_eq_left (t.start i),min_comm]

def Along (a b : Deck F n) (L : List (Stroke F n)) (D G : Matrix (Fin n) (Fin n) F) :=
  ∀ (x : Fin n → F) i t, t ≤ low b i L →
    atDepth a (D *ᵥ x) t i = atDepth b (G *ᵥ x) t i

structure Journey (a b : Deck F n) (L : List (Stroke F n)) (G : Matrix (Fin n) (Fin n) F) :
    Prop where
  trail : Trail a b L
  carries : Along a b L 1 G

theorem Journey.then_ (h : Journey a b L₁ D) (g : Journey b c L₂ G) :
    Journey a c (L₁ ++ L₂) (G*D) := by
  refine ⟨h.trail.chain g.trail,?_⟩
  intro x i t l
  rw [h.trail.low_append g.trail,le_min_iff] at l
  rw [h.carries x _ _ l.1,← mulVec_mulVec]
  simpa only [one_mulVec] using g.carries (D *ᵥ x) _ _ l.2

def Recorded (n : ℕ) (z' : Cabinet F) (l : List (Cabinet F)) (L : List (Stroke F n)) :=
  ∀ (m : Mem ℕ) (i : Fin n), Dawn.reduce z' (Dawn.recorded l m) i.val =
    min (m i.val) (low (deck n z') i L)

theorem entry (z : Cabinet F) (h : (Repair.printed z).1.1 = n)
    (m : Mem ℕ) (i : Fin n) :
    Dawn.reduce z m i.val = min (m i.val) (high (deck n z) i) :=
  tab_in _ _ (i.isLt.trans_eq h.symm)

theorem trace (k : Dawn.Foot q f z z' D G l₀) (v : ∀ i, TrueDepth (piles n z i)) :
    ∃ L, Trail (deck n z) (deck n z') L ∧ Along (deck n z) (deck n z') L D G ∧
      Recorded n z' l₀ L ∧ L.length = l₀.length := by
  induction k with
  | stop s _ =>
    exact ⟨[],.nil (aligned s.stacked v),fun _ _ _ _ => rfl,fun m i => entry _ s.length m i,rfl⟩
  | step w s _ ih =>
    obtain ⟨L,e,h,c,t⟩ := ih (StepView.next_depth w v)
    refine ⟨stroke w :: L,.cons (r:=stroke w) (both w v) e,?_,?_,congrArg Nat.succ t⟩
    · intro x i t b
      rw [low,le_min_iff] at b
      rw [bridge w v b.1 (b.2.trans (e.start i)),mulVec_mulVec]
      exact h x i t b.2
    intro m i
    rw [show Dawn.recorded (_::_) m = Dawn.recorded _ (Dawn.reduce _ m) from rfl,
      c,entry _ s.length,low,min_assoc]; rfl


end NR15.Ridge

import NR15.WP.Price

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Measure

variable {arg : Args F X} {y₀ : Answer F}

variable {z₀ : Test F X}
structure Ready (v : Sensor F X) (z : Test F X) (R V : Finset ℕ)
    (γ : ℕ → Bool) (rows : Rows) (mn mx : ℕ) (s : ℕ → ℕ) (i : ℕ)
    (a b : Col F) (β η : Bool) : Prop where
  window : Window R V γ mn mx rows
  panel : (cur z).1.1 = side rows β
  level : floor z = mn
  aonly : Only R γ a β
  bonly : Only R γ b η
  amax : Latest (pane R mn mx) a s i (found z)
  bmax : EndAt (pane R mn mx) b (top z)
  ashort : Short R a mx
  bshort : Short R b mx
  aread : ShowAt (pane R mn mx) (Cursor.value v (cur z)) a
  bread : ShowAt (pane R mn mx) (readAt (v.value (cur z).2.2.1) (second z)) b

def trim (x : Answer F) (a : Col F) := cap (cut x) a
def secondVal (x : Answer F) (a b : Col F) := residue (trim x a) b (coeff x)

def Decision (R V : Finset ℕ) (mn : ℕ) (a b : Col F) (x : Answer F) :=
  if reverse x then RankTest R V mn (trim x a) b (split x) (row x)
  else RankTest R V mn b (secondVal x a b) (split x) (row x)

theorem Ready.initial (v : Ready sens z₀ R V γ rows mn mx s i a b β η) :
    ShowAt (pane R mn mx)
      (readAt (sens.value (cur z₀).2.2.1) (Measure.initial z₀)) (cap (keep z₀) a) := by
  rw [Measure.initial,read_lower]
  exact v.aread.cut _

theorem Ready.peak (v : Ready sens z₀ R V γ rows mn mx s i a b β η) :
    EndAt (pane R mn mx) (cap (keep z₀) a) (found z₀) := by
  rw [keep,v.level];exact v.amax.tip

theorem Ready.small (v : Ready sens z₀ R V γ rows mn mx s i a b β η)
    (h : both z₀ ≠ true) :
    Decision R V mn a b (Measure.small z₀) := by
  simp only [Decision,reverse,Measure.small,trim,cut,secondVal,coeff,split,row,decide_eq_true_eq]
  split
  next q =>
    rw [min_eq_left q.le,max_eq_right q.le]
    exact separated v.peak (v.ashort.cap _) v.bmax v.bshort v.window.sub q
  next q =>
    rw [min_eq_right (le_of_not_gt q),max_eq_left (le_of_not_gt q)]
    refine rank_separated v.peak (v.ashort.cap _) v.bmax v.bshort v.window.sub
      (le_of_not_gt q) (or_iff_not_imp_left.mpr fun n t => ?_)
    exact h (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.pos_of_ne_zero n),decide_eq_true t⟩)

theorem Ready.same (v : Ready sens z₀ R V γ rows mn mx s i a b β η)
    (h : both z₀ = true) :
    β = η ∧ 0 < top z₀ ∧ found z₀ = top z₀ ∧
    scale sens z₀ = cap (keep z₀) a (top z₀-1) / b (top z₀-1) ∧ scale sens z₀ ≠ 0 := by
  have f := Bool.and_eq_true_iff.mp h
  have y : found z₀ = top z₀ := of_decide_eq_true f.2
  have t : 0 < top z₀ := y ▸ (of_decide_eq_true (p:=0 < found z₀) f.1)
  have e := v.peak
  rw [y] at e
  obtain ⟨m,n⟩ := e.1 t
  have u := (v.aonly.trim _).common v.bonly n (v.bmax.1 t).2
  have w : scale sens z₀ = _ := congrArg₂ (fun x y : F => x / y) (v.initial _ m) (v.bread _ m)
  exact ⟨u,t,y,w,by rw [w];exact divide_nonzero e v.bmax t⟩

end Measure
end NR15.WP

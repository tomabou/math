import NR15.WP.Effect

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

structure Given (v : Sensor F X) (z : Args F X) (R V : Finset ℕ)
    (γ : ℕ → Bool) (rows : Rows) (mn mx : ℕ) (s : ℕ → ℕ) (i : ℕ)
    (a b : Col F) (β η : Bool) : Prop where
  window : Window R V γ mn mx rows
  panel : z.1.1.1.1 = side rows β
  level : z.2.1 = mn
  aonly : Only R γ a β
  bonly : Only R γ b η
  link : Cursor.label z.1.1 = s
  aim : z.1.1.2.1.2.2 = i
  start : z.1.1.1.2 ≤ z.1.1.1.1.1
  skip : Beyond z.1.1.1.1 z.1.1.1.2 a s i
  bmax : EndAt (pane R mn mx) b z.2.2
  ashort : Short R a mx
  bshort : Short R b mx
  aread : ShowAt (pane R mn mx) (Cursor.value v z.1.1) a
  bread : ShowAt (pane R mn mx) (readAt (v.value z.1.1.2.2.1) z.1.2) b

variable (gg : Given sens arg R V γ rows mn mx s i a b β η)
include gg

theorem Given.listed : TraceOf (pane R mn mx) a arg.1.1.1.1 :=
  gg.panel.symm ▸ gg.window.columns gg.aonly

theorem Given.skip_to :
    Beyond arg.1.1.1.1 (Cursor.find sens arg.1.1) a s i :=
  (Cursor.spec gg.listed gg.aread gg.link gg.aim gg.start gg.skip).2

theorem Given.ready : Ready sens (turn sens arg) R V γ rows mn mx s i a b β η :=
  ⟨gg.window,gg.panel,gg.level,gg.aonly,gg.bonly,
    (Cursor.spec gg.listed gg.aread gg.link gg.aim gg.start gg.skip).1,
    gg.bmax,gg.ashort,gg.bshort,gg.aread,gg.bread⟩

theorem Given.agree (w : Includes p (pane R mn mx) s i j) :
    ∀ k ∈ R, k ∉ (p.group j).part → trim (run sens arg) a k = a k := by
  rw [trim,cut_eq,gg.level]
  exact gg.ready.amax.agree gg.window.sub (fun _ _ => rfl) gg.ashort w

theorem Given.trimmed (u : ℕ) (l : u < arg.1.1.1.1.1)
    (b : Cursor.find sens arg.1.1 ≤ u) :
    trim (run sens arg) a (arg.1.1.1.1.2 u) = 0 := by
  have m := gg.listed
  have e := (mem_pane.mp (m.1 _ l)).2.1
  rw [trim,cut_eq,gg.level,Cursor.main]
  refine ite_eq_right (not_lt.mpr (max_le e ?_))
  split
  · exact Nat.zero_le _
  next ne =>
    exact m.2.1 _ _ (by omega) l

theorem Given.next (_l : reverse (run sens arg) = false) :
    Beyond arg.1.1.1.1 (left (run sens arg)) (secondVal (run sens arg) a b) r j := by
  rw [left_eq]
  split
  · exact beyond_all _ _ _ _
  next h =>
    have q : coeff (run sens arg) = 0 := not_ne_iff.mp (mt gg.ready.main.1.mp h)
    rw [secondVal,residue,q,zero_smul,sub_zero]
    intro k h u t
    exact False.elim (t (gg.trimmed k h u))

theorem Given.again (_l : reverse (run sens arg) = true) :
    Beyond arg.1.1.1.1 (left (run sens arg)) a s i := by
  rw [left_eq]
  split
  · exact beyond_all _ _ _ _
  exact gg.skip_to

end Measure
end NR15.WP

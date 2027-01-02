import NR15.Line.Fare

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

open Back
namespace Line
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}

/-- State observed at the entrance of a layer, with an auxiliary
history used only for the proof. The output map reads physical state.
The balance may depend on the final partition and spent tickets. -/
structure Station (D : Level M) (Z Y : Type) where
  see : Y → Z
  log : Y → Log F
  sound : Atlas R V A → Y → Prop
  cover : Atlas R V A → Caps → Y → Prop
  budget : Atlas R V A → Atlas R V A → Caps → Y → ℕ

variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
def Station.Ok (e : Station D₀ Z Y) (p : Atlas R V A) (x : Y) :=
  Log.Valid D₀ p (e.log x) ∧ e.sound p x

def Station.Safe (e : Station D₀ Z Y) (q : Atlas R V A) (T : Caps) (x : Y) :=
  Log.Covered D₀ q T (e.log x) ∧ e.cover q T x

def Station.cost (e : Station D₀ Z Y) (x : Y) (a b : Head F) :=
  fare D₀ (e.log x) (ticket a) (ticket b) + 32*M.scale

def Station.Fail (e : Station D₀ Z Y) (p q : Atlas R V A)
    (x y : Y) (a b : Head F) (time : ℕ) :=
  ∀ o T, q.Next o → M.bank o T → e.Safe o T x → FailPass D₀ o T a b →
    e.Safe o T y ∧ time * M.scale + e.budget q o T y ≤ e.budget p o T x + e.cost x a b

def Station.Won (e : Station D₀ Z Y) (p q : Atlas R V A)
    (x : Y) (a b : Head F) (v w : Col F) (time : ℕ) :=
  ∀ o T, q.Next o → M.bank o T → e.Safe o T x → Entries D₀ o T a b →
    M.prize T D₀.cut v w → time * M.scale ≤ e.budget p o T x + e.cost x a b

/-- In particular, initial log validity and cost are proved separately.
No time bounds on an unexpanded comparison are assumed in a top-level run. -/
structure Behavior (chan : Channel F Z) (box : Station D₀ Z Y) : Prop where
  laws : chan.Laws
  passive : ∀ {p u}, box.Ok p u → Relay chan M.conf (box.see u)
  later : ∀ {p q u}, box.Ok p u → Apart D₀.start p q → box.Ok q u
  cheaper : ∀ {p q u}, box.Ok p u → Apart D₀.start p q →
    ∀ o T, box.budget q o T u ≤ box.budget p o T u
  compare : ∀ {p u x y a b r L root}, box.Ok p u →
    Inquiry D₀ p (box.log u) x y a b → M.Desk root L p r →
    (∃ q v t k, chan (box.see u,false,r) [probe (x,y)] (box.see v,false,t) k ∧
      Seal D₀.start p q ∧ q.key (name x) = q.key (name y) ∧ M.Desk root L q t ∧
      box.Ok q v ∧ box.log v = (box.log u).send D₀ x y ∧ box.Fail p q u v x y k) ∨
    (∃ q z t k, chan (box.see u,false,r) [probe (x,y)] (z,true,t) k ∧
      p.Next q ∧ M.Hit root L q t a b ∧ box.Won p q u x y a b k)

theorem Behavior.fresh (_h : Behavior chan box) (x : box.Ok p u₀)
    (e : p.Fresh (D₀.key i)) : i ∉ (box.log u₀).used := x.1.free e

theorem Behavior.up (h : Behavior chan box) (x : box.Ok p u₀) (e : Apart D₀.start p q) :
    box.Ok q u₀ ∧ box.budget q o T u₀ ≤ box.budget p o T u₀ :=
  ⟨h.later x e,h.cheaper x e o T⟩

end Line
end NR15.WP

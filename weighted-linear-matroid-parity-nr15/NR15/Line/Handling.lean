import NR15.Line.Export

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
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}

structure Target (J : Zone D₀ X) (p : Atlas R V A) (a₀ : Log F)
    (f : Film F) (a : Col F)  : Prop extends Export J f a where
  live : Present R a
  agree : p.Agrees (key f) a
  matchLog : a₀.Same (J.head f)

theorem Target.next (v : Target J p a₀ f₀ a) (h : p.Next q) :
    Target J q a₀ f₀ a := { v with agree := v.agree.later h }

def given (J : Zone D₀ X) (o : Atlas R V A) (T : Caps) (f : Film F) :=
  Granted D₀ o T (J.head f)

def condition (J : Zone D₀ X) (o : Atlas R V A) (T : Caps)
    (f d : Film F) (a : Col F) :=
  given J o T f ∧ (Present R a → given J o T d) ∧ M.allow o T (key d)

def updated (J : Zone D₀ X) (l : Log F) (x d : Film F) (a : Col F) : Log F := by
  classical
  exact if Present R a then l.send D₀ (J.head x) (J.head d) else l

def delivery (J : Zone D₀ X) (l : Log F) (x d : Film F) (a : Col F) : ℕ := by
  classical
  exact if Present R a then fare D₀ l (idOf x) (idOf d) else 0

structure Seek (J : Zone D₀ X) (p : Atlas R V A) (l : Log F)
    (x d : Film F) (a b : Col F) : Prop where
  dest : Target J p l d b
  source : Export J x a
  live : Present R a → p.Agrees (key x) a
  dead : ¬Present R a → p.Agrees (key x) b
  known : l.Same (J.head x)
  distinct : idOf x ≠ idOf d

theorem Seek.ask (e : Seek J p a₀ f₀ f₁ a b) (w : Present R a) :
    Inquiry D₀ p a₀ (J.head f₀) (J.head f₁) a b :=
  ⟨e.source.letter (e.live w) w,e.dest.letter e.dest.agree e.dest.live,
    e.distinct,e.known,e.dest.matchLog⟩

def Station.paid (box : Station D₀ Z Y) (J : Zone D₀ X) (p q : Atlas R V A)
    (v w : Y) (x d : Film F) (a : Col F) (t : ℕ) :=
  ∀ o T, q.Next o → M.bank o T → box.Safe o T v → condition J o T x d a →
    box.Safe o T w ∧ t*M.scale + box.budget q o T w ≤
      box.budget p o T v + delivery J (box.log v) x d a + 32*M.scale

structure Handling (J : Zone D₀ X) (chan : Channel F Z) (box : Station D₀ Z Y) : Prop where
  laws : chan.Laws
  passive : ∀ {p u}, box.Ok p u → Relay chan M.conf (box.see u)
  later : ∀ {p q u}, box.Ok p u → Apart D₀.start p q → box.Ok q u
  cheaper : ∀ {p q u}, box.Ok p u → Apart D₀.start p q →
    ∀ o T, box.budget q o T u ≤ box.budget p o T u
  compare : ∀ {p u x d a b r L root}, box.Ok p u →
    Seek J p (box.log u) x d a b → M.Desk root L p r →
    (∃ q v t k, chan (box.see u,false,r) [Back.query x d] (box.see v,false,t) k ∧
      Seal D₀.start p q ∧ q.key (key x) = q.key (key d) ∧ M.Desk root L q t ∧
      box.Ok q v ∧ box.log v = updated J (box.log u) x d a ∧ box.paid J p q u v x d a k) ∨
    (∃ q z t k, chan (box.see u,false,r) [Back.query x d] (z,true,t) k ∧
      p.Next q ∧ M.Hit root L q t a b ∧
      box.Won p q u (J.head x) (J.head d) a b k)

end Line
end NR15.WP

import NR15.Line.History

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

structure Point (M : Model R V A) (Y : Type) where
  map : Atlas R V A
  row : Index F
  base : Y
  out : Reply F

abbrev Deck (F : Type) := Context F × ℕ
variable {w₀ w₁ w₂ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}

def Point.hub (w : Point M Y) (box : Station D₀ Z Y) : Z × Hub F := (box.see w.base,false,w.out)
def Point.state (w : Point M Y) (J : Zone D₀ X) (deck : Deck F) : Back.State F X :=
  (J.cfg,w.row,deck)

structure Lab (J : Zone D₀ X) (g : Front.Book R V A sens)
    (chan : Channel F Z) (box : Station D₀ Z Y) (tariff : Rate (Back.State F X)) : Prop where
  mat : Match J g
  port : Handling J chan box

structure At (J : Zone D₀ X) (g : Front.Book R V A sens)
    (box : Station D₀ Z Y) (root : ℕ) (L : List (Action F)) (w : Point M Y) : Prop where
  ok : box.Ok w.map w.base
  dir : Directory J g (box.log w.base) w.map w.row
  desk : M.Desk root L w.map w.out

def March (sens : Sensor F X) (J : Zone D₀ X) (tariff : Rate (Back.State F X))
    (chan : Channel F Z) (box : Station D₀ Z Y) (deck : Deck F)
    (w : Point M Y) (l : List (Job F)) (t : Point M Y) (r : List (Job F)) (time : ℕ) :=
  Runs (robot sens) tariff chan (w.state J deck) l (w.hub box) (t.state J deck) r (t.hub box) time

def Strike (sens : Sensor F X) (J : Zone D₀ X) (tariff : Rate (Back.State F X))
    (chan : Channel F Z) (box : Station D₀ Z Y) (deck : Deck F)
    (w : Point M Y) (l : List (Job F)) (q : Atlas R V A) (root : ℕ)
    (L : List (Action F)) (a b : Col F) (time : ℕ) :=
  ∃ s m z r, Runs (robot sens) tariff chan (w.state J deck) l (w.hub box)
      s m (z,true,r) time ∧ M.Hit root L q r a b

theorem March.chain (v : March sens J tariff chan box deck w₀ l₀ w₁ l₁ i)
    (t : March sens J tariff chan box deck w₁ l₁ w₂ l₂ j) (h : chan.Laws) :
    March sens J tariff chan box deck w₀ l₀ w₂ l₂ (i+j) := Runs.chain v t h

theorem Strike.extend (e : Strike sens J tariff chan box deck w₁ l₁ q root L a b j)
    (v : March sens J tariff chan box deck w₀ l₀ w₁ l₁ i) (h : chan.Laws) :
    Strike sens J tariff chan box deck w₀ l₀ q root L a b (i+j) := by
  obtain ⟨_,_,_,_,z,t⟩ := e
  exact ⟨_,_,_,_,Runs.chain v z h,t⟩

theorem Strike.lift (e : Strike sens J tariff chan box deck w₀ l₀ q root L a b i)
    (h : ∀ t, M.Hit root L q t a b → M.Hit root W q t c d) :
    Strike sens J tariff chan box deck w₀ l₀ q root W c d i := by
  obtain ⟨_,_,_,_,z,t⟩ := e
  exact ⟨_,_,_,_,z,h _ t⟩

theorem Strike.hit (e : Strike sens J tariff chan box deck w₀ l₀ q root L a b i) :
    ∃ P, Best R (Pair V A a b) P := by
  obtain ⟨_,_,_,_,_,t⟩ := e
  exact Hit.exists t

end Line
end NR15.WP

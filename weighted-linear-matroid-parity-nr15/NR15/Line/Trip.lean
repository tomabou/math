import NR15.Line.Lock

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
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}

def reportAt (J : Zone D₀ X) (box : Station D₀ Z Y) (w : Point M Y)
    (i k : ℕ) (a : Col F) (f : Film F) :=
  levelFee J (box.log w.base) i (idOf f) a + k + 8*M.scale

def stepJob (s : Front.State F X) (k : ℕ) (x d : Film F) :=
  walk ((Front.dsu s,k),x,d)

def Spares (J : Zone D₀ X) (g : Front.Book R V A sens) (s : Front.State F X)
    (w : Point M Y) (i : ℕ) :=
  ∀ j, Front.Chief g s j → j < g.hi → j < i → active w.row j = false → Slot D₀ w.map j

structure Trip (J : Zone D₀ X) (g : Front.Book R V A sens) (box : Station D₀ Z Y)
    (s : Front.State F X) (x d : Film F) (a b : Col F) (i k : ℕ)
    (w : Point M Y) (root : ℕ) (L : List (Action F)) : Prop where
  atPoint : At J g box root L w
  sync : Front.Sync g s w.map
  actor : Carries g x i a
  pure : Only R g.hue a (g.ink i)
  low : Short R a i
  top : Short R a g.hi
  live : Present R a
  prior : Past g w.map d i k a
  start : k ≤ g.weight i
  pending : Pending J w.map (box.log w.base) d b
  member : idOf d ∈ g.domain
  empty : Slot D₀ w.map i
  inactive : active w.row i = false
  spares : Spares J g s w i

structure Returned (J : Zone D₀ X) (g : Front.Book R V A sens)
    (box : Station D₀ Z Y) (d : Film F) (a b : Col F) (i k : ℕ)
    (w t : Point M Y) (root : ℕ) (L : List (Action F)) (n : ℕ) : Prop where
  ready : At J g box root L t
  saved : Saved J t.map (box.log t.base) d b
  agree : t.map.Agrees (key d) a
  motion : Motion J box w t i
  touched : ∀ j ∈ g.zone, a j ≠ 0 → t.map.key j = t.map.key (key d)
  paid : ∀ o T, t.map.Next o → M.bank o T → box.Safe o T w.base →
    M.allow o T (key d) → Permit D₀ o T i (key d) → Deferred J o T d →
    box.Safe o T t.base ∧
    n*M.scale + purse J g box o T t ≤ purse J g box o T w + reportAt J box w i k a d

  upper : ∀ j, g.hi ≤ j → active t.row j = active w.row j

structure Rewarded (J : Zone D₀ X) (g : Front.Book R V A sens)
    (box : Station D₀ Z Y) (d : Film F) (a b : Col F) (i k : ℕ)
    (w : Point M Y) (q : Atlas R V A) (n : ℕ) : Prop where
  next : w.map.Next q
  paid : ∀ o T u, q.Next o → M.bank o T → box.Safe o T w.base →
    D₀.cut ≤ u → Short R a u → M.prize T u a b → PaidTicket D₀ T i → Deferred J o T d →
    n*M.scale + frozen J T w.row i ≤ purse J g box o T w + reportAt J box w i k a d

def Route (J : Zone D₀ X) (g : Front.Book R V A sens)
    (chan : Channel F Z) (box : Station D₀ Z Y) (tariff : Rate (Back.State F X))
    (s : Front.State F X) (x d : Film F) (a b : Col F) (i k : ℕ)
    (w : Point M Y) (root : ℕ) (L : List (Action F)) (deck : Deck F) (l : List (Job F)) :=
  (∃ t n, March sens J tariff chan box deck w (stepJob s k x d :: l) t l n ∧
    Returned J g box d a b i k w t root L n) ∨
  (∃ q n, Strike sens J tariff chan box deck w (stepJob s k x d :: l) q root L a b n ∧
    Rewarded J g box d a b i k w q n)

end Line
end NR15.WP

import NR15.Upper.Hidden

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

open Line
namespace Pass
open Back (Film idOf ink key anchor active Carries ClearFilm Warm Settings Index Ready Shape reserve)
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Front.Job F)}
  {tariff : Rate (Back.State F X)}
variable {s₂ s₃ s₄ : Front.State F X} {result : Measure.Answer F}
  {ρ₀ : Rate (Front.State F X)} {m₀ m₁ : Msg F} {G₀ G₁ G₂ G₃ : Finset ℕ}
  {stack stack₁ stack₂ : Back.Context F} {u₃ : Y}
variable {via : CacheChan F Z} {z₀ z₁ z₂ : Z × Hub F}
  {mask₀ mask₁ : Caps → Prop} {seat : ℕ → Z × Hub F}
open Front (Book Fit Chief Query Step Sync Advance Order Tree Group Process Sent InClass
  minId upper lower standing childJobs trial jobs give refund ask proc connect repeatJob finish
  endCall nextCall labor allowance advanceSkip)
open Measure (row reverse trim secondVal)

variable {feed : Feed F X Z} {r₂ r₃ : Reply F}
  {fr : Back.Frame F} {b₀ b₁ b₂ : List (Back.Job F)}
  {e₀ e₁ e₂ : Back.State F X} {z₃ z₄ : StageB F X Z × Hub F}
variable {frames frames₁ frames₂ : List (Back.Frame F)}
  {l₃ l₄ : List (Front.Job F)}
variable {act₁ act₂ : Action F} {f₃ f₄ f₅ : Film F} {i₀ i₁ i₂ i₃ k₀ k₁ k₂ k₃ : ℕ}
open Measure (coeff split cut child left)
open Back (fed)
variable {fr₀ fr₁ : Back.Frame F}

variable {lim₀ lim₁ : ℕ} {st₀ : Back.Context F}
open Front (Direct Turn Protect remember)


def surplus (J : Zone D₀ X) (i : ℕ) :=
  128*J.fee i + 2*privateFee J i

def stakes (J : Zone D₀ X) (v : Index F) (s : Front.State F X) (i j : ℕ) :=
  tickets J v (upper s i j) (lower s i j)

structure Opened (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (st : Back.Context F) (_G : Finset ℕ)
    (s : Front.State F X) (i j root : ℕ) (L : List (Action F)) : Prop where
  atPoint : At J g box root L w
  sync : Sync g s w.map
  order : Order g s i j
  noLoan : ¬loaned st (upper s i j)
  pool : Available J g s w (upper s i j)

structure Dropped (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (G : Finset ℕ) (s : Front.State F X) (i j : ℕ)
    (t : Point M Y) (H : Finset ℕ) (v : Front.State F X)
    (root : ℕ) (L : List (Action F)) (n : ℕ) : Prop where
  ready : At J g box root L t
  sync : Sync g v t.map
  tie : t.map.key (g.tag i) = t.map.key (g.tag j)
  shift : Shift J g box w t v (upper s i j)
  left : ¬Chief g v (upper s i j)
  paid : ∀ o T z, t.map.Next o → Fund J g box w o T →
    M.allow o T (g.tag j) → upper s i j < z →
    box.Safe o T t.base ∧
      n*M.scale + purseAt J g box o T t H v z + owed J v t.row (lower s i j) +
        surplus J (upper s i j) ≤ purseAt J g box o T w G s z + stakes J w.row s i j

structure FoundAt (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (G : Finset ℕ) (s : Front.State F X) (i j : ℕ)
    (q : Atlas R V A) (n : ℕ) : Prop where
  next : w.map.Next q
  paid : ∀ o T z u, q.Next o → Fund J g box w o T → upper s i j < z →
    D₀.cut ≤ u → Short R (g.val (upper s i j)) u → Short R (g.val (lower s i j)) u →
    M.prize T u (g.val i) (g.val j) →
      n*M.scale + surplus J (upper s i j) ≤
        purseAt J g box o T w G s z + stakes J w.row s i j

def Asked (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (ρ : Rate (Front.State F X)) (feed : Feed F X Z)
    (w : Point M Y) (st : Back.Context F) (G : Finset ℕ)
    (s : Front.State F X) (i j : ℕ)
    (v : Front.State F X) (root : ℕ) (L : List (Action F)) (l : List (Front.Job F)) :=
  (∃ t H n, Active J sens box ρ feed w st G s (ask F i j :: l) t st H v l n ∧
    Dropped J g box w G s i j t H v root L n) ∨
  (∃ q n, WinAt J sens box ρ feed w st G s (ask F i j :: l) q root L (g.val i) (g.val j) n ∧
    FoundAt J g box w G s i j q n)

def OnOrder (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (ρ : Rate (Front.State F X)) (feed : Feed F X Z)
    (s : Front.State F X) (i j : ℕ) (v : Front.State F X) :=
  ∀ {w frames G root L}, Opened J g box w (pack frames) G s i j root L →
    ∀ l, Asked J g box ρ feed w (pack frames) G s i j v root L l

theorem paid_surplus (h : Match J g) (i : ℕ) :
    carry J i (g.weight i) + 6*M.scale + surplus J i ≤ score J i := by
  have z := small_fee h i
  unfold carry surplus score;omega

end Pass
end NR15.WP

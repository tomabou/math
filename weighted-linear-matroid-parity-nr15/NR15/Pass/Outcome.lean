import NR15.Pass.Charge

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


def dispatchCost (J : Zone D₀ X) (idx : Index F) (i j : ℕ) :=
  32*J.fee i + privateFee J i + tickets J idx i j

structure Fund (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (o : Atlas R V A) (T : Caps) : Prop where
  bank : M.bank o T
  cash : Finance J g o T
  safe : box.Safe o T w.base

structure Lost (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w t : Point M Y) (i j : ℕ) (a : Col F) (root : ℕ) (L : List (Action F))
    (n : ℕ) : Prop where
  ready : At J g box root L t
  motion : Motion J box w t i
  agree : t.map.Agrees (g.tag j) a
  paid : ∀ o T, t.map.Next o → Fund J g box w o T →
    M.charged T i → Permission M o T i (g.tag j) → box.Safe o T t.base ∧
      n*M.scale + escrow J g box o T t + payback J t.row j ≤
        escrow J g box o T w + dispatchCost J w.row i j

structure Won (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (q : Atlas R V A) (i j : ℕ) (a : Col F) (n : ℕ) : Prop where
  next : w.map.Next q
  paid : ∀ o T u, q.Next o → Fund J g box w o T → M.charged T i → M.charged T j →
    D₀.cut ≤ u → Short R a u → Short R (g.val j) u →
    M.prize T u a (g.val j) → n*M.scale ≤ escrow J g box o T w + dispatchCost J w.row i j

def Outcome (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (feed : Feed F X Z) (w : Point M Y) (st : Back.Context F) (G : Finset ℕ)
    (s : Front.State F X) (i j : ℕ) (a : Col F) (root : ℕ) (L : List (Action F))
    (r : Measure.Answer F) :=
  (∃ t n, Gate J sens box feed w st G (Front.branch s i j r) t st 1 n ∧
    Lost J g box w t i j a root L n) ∨
  (∃ q n, Early J sens box feed w st G (Front.branch s i j r) q root L a (g.val j) n ∧
    Won J g box w q i j a n)

theorem Fund.output (f : Fund J g box w₀ o T) (r : Reply F) :
    Fund J g box (w₀.change r) o T := ⟨f.bank,f.cash,f.safe⟩
theorem Fund.advance (f : Fund J g box w₀ o T) (v : box.Safe o T w₁.base) :
    Fund J g box w₁ o T := ⟨f.bank,f.cash,v⟩
theorem Fund.grant (f : Fund J g box w₀ o T) (h : p.Next o)
    (u : Permission M o T i j) : Grant J g p i j T := ⟨o,h,f.bank,f.cash,u⟩

theorem escrow_change (w : Point M Y) (r : Reply F) :
    escrow J g box o T (w.change r) = escrow J g box o T w := rfl

theorem balance_change (w : Point M Y) (r : Reply F) :
    balance J g box o T (w.change r) G₀ = balance J g box o T w G₀ := rfl

theorem Early.lift (v : Early J sens box feed w₀ stack G₀ m₀ q root L a b k)
    (u : ∀ r, M.Hit root L q r a b → M.Hit root W q r c d) :
    Early J sens box feed w₀ stack G₀ m₀ q root W c d k := by
  obtain ⟨_,_,y,f⟩ := v;exact ⟨_,_,y,u _ f⟩

end Pass
end NR15.WP

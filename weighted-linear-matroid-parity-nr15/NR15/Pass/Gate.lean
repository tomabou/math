import NR15.Pass.Screen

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

abbrev PortA (F X Z : Type) := (Finset ℕ × StageB F X Z) × Hub F
def Begin (J : Zone D₀ X) (sens : Sensor F X) (box : Station D₀ Z Y)
    (w : Point M Y) (u : Back.Context F) (G : Finset ℕ) :=
  inlet J sens box w u G

def Gate (J : Zone D₀ X) (sens : Sensor F X) (box : Station D₀ Z Y)
    (feed : Feed F X Z) (w : Point M Y) (stack : Back.Context F) (G : Finset ℕ)
    (m : Msg F) (t : Point M Y) (st : Back.Context F) (n k : ℕ) :=
  feed (inlet J sens box w stack G) [m] (baseState J sens box t st G n) k

def Early (J : Zone D₀ X) (sens : Sensor F X) (box : Station D₀ Z Y)
    (feed : Feed F X Z) (w : Point M Y) (stack : Back.Context F) (G : Finset ℕ)
    (m : Msg F) (q : Atlas R V A) (root : ℕ) (L : List (Action F))
    (a b : Col F) (k : ℕ) :=
  ∃ z r, feed (inlet J sens box w stack G) [m] (z,true,r) k ∧ M.Hit root L q r a b

def Active (J : Zone D₀ X) (sens : Sensor F X) (box : Station D₀ Z Y)
    (ρ : Rate (Front.State F X)) (feed : Feed F X Z)
    (w : Point M Y) (stack : Back.Context F) (G : Finset ℕ)
    (s : Front.State F X) (l : List (Front.Job F))
    (t : Point M Y) (st : Back.Context F) (U : Finset ℕ)
    (r : Front.State F X) (x : List (Front.Job F)) (k : ℕ) :=
  Process sens ρ feed s l (inlet J sens box w stack G) r x (inlet J sens box t st U) k

def WinAt (J : Zone D₀ X) (sens : Sensor F X) (box : Station D₀ Z Y)
    (ρ : Rate (Front.State F X)) (feed : Feed F X Z)
    (w : Point M Y) (stack : Back.Context F) (G : Finset ℕ)
    (s : Front.State F X) (l : List (Front.Job F))
    (q : Atlas R V A) (root : ℕ) (L : List (Action F)) (a b : Col F) (k : ℕ) :=
  ∃ v d z r, Process sens ρ feed s l (inlet J sens box w stack G) v d (z,true,r) k ∧
    M.Hit root L q r a b

theorem Active.chain
    (h : Active J sens box ρ₀ feed w₀ stack G₀ s₀ l₀ w₁ stack₁ G₁ s₁ l₁ i)
    (v : Active J sens box ρ₀ feed w₁ stack₁ G₁ s₁ l₁ w₂ stack₂ G₂ s₂ l₂ j)
    (e : feed.Laws) :
    Active J sens box ρ₀ feed w₀ stack G₀ s₀ l₀ w₂ stack₂ G₂ s₂ l₂ (i+j) :=
  Runs.chain h v e

theorem WinAt.extend
    (v : WinAt J sens box ρ₀ feed w₁ stack₁ G₁ s₁ l₁ q root L a b j)
    (h : Active J sens box ρ₀ feed w₀ stack G₀ s₀ l₀ w₁ stack₁ G₁ s₁ l₁ i)
    (e : feed.Laws) :
    WinAt J sens box ρ₀ feed w₀ stack G₀ s₀ l₀ q root L a b (i+j) := by
  obtain ⟨_,_,_,_,t,m⟩ := v
  exact ⟨_,_,_,_,Runs.chain h t e,m⟩

theorem WinAt.lift (v : WinAt J sens box ρ₀ feed w₀ stack G₀ s₀ l₀ q root L a b i)
    (h : ∀ t, M.Hit root L q t a b → M.Hit root W q t c d) :
    WinAt J sens box ρ₀ feed w₀ stack G₀ s₀ l₀ q root W c d i := by
  obtain ⟨_,_,_,_,t,m⟩ := v;exact ⟨_,_,_,_,t,h _ m⟩

theorem WinAt.best (v : WinAt J sens box ρ₀ feed w₀ stack G₀ s₀ l₀ q root L a b i) :
    ∃ P, Best R (Pair V A a b) P := by
  obtain ⟨_,_,_,_,_,m⟩ := v;exact Hit.exists m

end Pass
end NR15.WP

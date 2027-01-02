import NR15.Pass.Trail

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

def cooked (J : Zone D₀ X) (s : Front.State F X) (G : Finset ℕ) (i : ℕ) :=
  Back.load J.cfg (warmTable J G) (Front.atId s i)

def loaned (st : Back.Context F) (i : ℕ) :=
  st.1 ≠ 0 ∧ idOf (Stack.front st).1 = i

def SourceAt (J : Zone D₀ X) (g : Book R V A sens) (w : Point M Y)
    (stack : Back.Context F) (G : Finset ℕ) (i : ℕ) (a : Col F) :=
  (¬loaned stack i ∧ a = g.val i ∧ Told J G i) ∨
  (loaned stack i ∧ ClearFilm g (Stack.front stack).1 i a ∧ active w.row i = false)

theorem SourceAt.basic (e : ¬loaned stack i) (h : Told J G₀ i) :
    SourceAt J g w₀ stack G₀ i (g.val i) := .inl ⟨e,rfl,h⟩

theorem SourceAt.loan (e : ClearFilm g fr.1 i a) (v : active w₀.row i = false) :
    SourceAt J g w₀ (pack (fr :: frames)) G₀ i a := by
  have h : Stack.front (pack (fr :: frames)) = fr := Stack.get_put ..
  right
  rw [loaned,h]
  exact ⟨⟨Nat.succ_ne_zero _,e.ticket⟩,e,v⟩

theorem loaned.above (h : idOf fr.1 = i) (v : j < i) :
    ¬loaned (pack (fr::frames)) j := by
  intro t
  have x : Stack.front (pack (fr :: frames)) = fr := Stack.get_put ..
  exact v.ne (t.2.symm.trans ((congrArg (fun f => idOf f.1) x).trans h))

theorem SourceAt.more (e : SourceAt J g w₀ stack G₀ i a) (x : G₀ ⊆ G₁) :
    SourceAt J g w₀ stack G₁ i a := by
  rcases e with ⟨u,v,t⟩|e
  · exact .inl ⟨u,v,t.more x⟩
  exact .inr e

def selectFilm (J : Zone D₀ X) (s : Front.State F X) (G : Finset ℕ)
    (st : Back.Context F) (i : ℕ) :=
  if st.1 = 0 then Back.main J.cfg.low J.cfg.high (cooked J s G i)
  else if idOf (Stack.front st).1 = i then (Stack.front st).1
  else Back.main J.cfg.low J.cfg.high (cooked J s G i)

theorem SourceAt.read (e : SourceAt J g w₀ stack G₀ i a) (v : Match J g)
    (f : Fit g s₀) (h : i ∈ g.domain) :
    ClearFilm g (selectFilm J s₀ G₀ stack i) i a ∧
    (active w₀.row i = true → a = g.val i ∧ key (selectFilm J s₀ G₀ stack i) = g.tag i) := by
  unfold selectFilm
  rcases e with ⟨u,rfl,t⟩|⟨⟨u,m⟩,y,z⟩
  · have x : Warm g i (cooked J s₀ G₀ i) := t.hot v f h
    rw [v.shape.lo,v.shape.hi]
    split
    · exact ⟨x.input h,fun _ => ⟨rfl,x.key⟩⟩
    next y =>
      rw [ite_eq_right (show idOf (Stack.front stack).1 ≠ i from fun b => u ⟨y,b⟩)]
      exact ⟨x.input h,fun _ => ⟨rfl,x.key⟩⟩
  rw [ite_eq_right u,ite_eq_left m,z]
  exact ⟨y,fun h => (Bool.false_ne_true h).elim⟩

end Pass
end NR15.WP

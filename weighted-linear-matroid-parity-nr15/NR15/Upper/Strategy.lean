import NR15.Upper.Shift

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


def purseAt (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (o : Atlas R V A) (T : Caps) (w : Point M Y) (G : Finset ℕ)
    (s : Front.State F X) (z : ℕ) :=
  balance J g box o T w G + holdings J g T s z

theorem purseAt_change (w : Point M Y) (r : Reply F) :
    purseAt J g box o T (w.change r) G₀ s₀ u = purseAt J g box o T w G₀ s₀ u := rfl

structure Loss (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (G : Finset ℕ) (s : Front.State F X)
    (i j : ℕ) (a : Col F) (k : ℕ)
    (t : Point M Y) (H : Finset ℕ) (v : Front.State F X)
    (root : ℕ) (L : List (Action F)) (n : ℕ) : Prop where
  ready : At J g box root L t
  shift : Shift J g box w t v i
  agree : t.map.Agrees (g.tag j) a
  paid : ∀ o T z, t.map.Next o → Fund J g box w o T →
    M.charged T i → Permission M o T i (g.tag j) → j < z → Short R a z →
    box.Safe o T t.base ∧
      n*M.scale + purseAt J g box o T t H v z + owed J v t.row j ≤
        purseAt J g box o T w G s z + localCost J w.row i j k

structure Gain (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (w : Point M Y) (G : Finset ℕ) (s : Front.State F X)
    (i j : ℕ) (a : Col F) (k : ℕ)
    (q : Atlas R V A) (n : ℕ) : Prop where
  next : w.map.Next q
  paid : ∀ o T z u, q.Next o → Fund J g box w o T → M.charged T i →
    j < z → Short R a z → D₀.cut ≤ u → Short R a u → Short R (g.val j) u →
    M.prize T u a (g.val j) →
      n*M.scale ≤ purseAt J g box o T w G s z + localCost J w.row i j k

def Pathway (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (ρ : Rate (Front.State F X)) (feed : Feed F X Z)
    (w : Point M Y) (st : Back.Context F) (G : Finset ℕ)
    (s : Front.State F X) (i j : ℕ) (a : Col F) (f : Ref F) (k : ℕ)
    (v : Front.State F X) (root : ℕ) (L : List (Action F)) (l : List (Front.Job F)) :=
  (∃ t H n, Active J sens box ρ feed w st G s (proc i j f k :: l) t st H v l n ∧
    Loss J g box w G s i j a k t H v root L n) ∨
  (∃ q n, WinAt J sens box ρ feed w st G s (proc i j f k :: l) q root L a (g.val j) n ∧
    Gain J g box w G s i j a k q n)

def Strategy (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (ρ : Rate (Front.State F X)) (feed : Feed F X Z)
    (s : Front.State F X) (i j : ℕ) (a : Col F) (f : Ref F) (k : ℕ)
    (v : Front.State F X) :=
  ∀ {w frames G root L}, Entry J g box w (pack frames) G s i j a f k root L →
    ∀ l, Pathway J g box ρ feed w (pack frames) G s i j a f k v root L l

theorem Loss.sync (e : Loss J g box w₀ G₀ s₀ i j a k w₁ G₁ s₁ root L n)
    (t : Front.Tree g s₀ i j a ref₀ k s₁) (v : Sync g s₀ w₀.map) :
    Sync g s₁ w₁.map :=
  (t.bypass (v.later e.shift.next) (u:=g.tag j) ⟨rfl,e.agree⟩).sync

theorem fully_charged (v : Match J g) (m : Finance J g o T) (x : Chief g s₀ j)
    (w : Fit g s₀) (h : M.sufficient o T (g.tag j)) : M.charged T j := by
  rcases lt_or_ge j g.hi with r|r
  · exact h j (Proofs.head v x w r) (by rw [Proofs.real v x.mem r])
  exact (m _ x.mem r).1

theorem victory (f : M.bank o T) (v : q.Next o) (e : q.Agrees i a)
    (c : M.prize T u a b) (l : Short R a u) (s : Best R (Pair V A a b) P) :
    M.sufficient o T i :=
  Award.full c M.dag M.heads (Patron.funds f) s l (e.later v)

end Pass
end NR15.WP

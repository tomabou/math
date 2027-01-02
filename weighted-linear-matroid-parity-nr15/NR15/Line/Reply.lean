import NR15.Line.Grant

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

def extraAt (J : Zone D₀ X) (box : Station D₀ Z Y) (w : Point M Y) (x d : Film F) :=
  extra J (box.log w.base) (idOf x) (idOf d)

structure Compared (J : Zone D₀ X) (g : Front.Book R V A sens)
    (box : Station D₀ Z Y) (root : ℕ) (L : List (Action F)) (f d : Film F)
    (a b : Col F) (w t : Point M Y) (k : ℕ) : Prop where
  ready : At J g box root L t
  motion : ∀ i, Motion J box w t i
  tied : t.map.key (key f) = t.map.key (key d)
  saved : Saved J t.map (box.log t.base) d b
  agree : t.map.Agrees (key d) a
  paid : ∀ o T, t.map.Next o → M.bank o T → box.Safe o T w.base →
    M.allow o T (key d) → Deferred J o T f → Deferred J o T d →
    (¬Present R a → given J o T f) →
    box.Safe o T t.base ∧
      k*M.scale + purse J g box o T t + margin D₀ w.row f d ≤
      purse J g box o T w + extraAt J box w f d + M.scale

structure Reward (J : Zone D₀ X) (g : Front.Book R V A sens)
    (box : Station D₀ Z Y) (f d : Film F)
    (a b : Col F) (w : Point M Y) (q : Atlas R V A) (k : ℕ) : Prop where
  next : w.map.Next q
  price : ∀ o T, q.Next o → M.bank o T → box.Safe o T w.base →
    Deferred J o T f → Deferred J o T d → M.prize T D₀.cut a b →
      k*M.scale + 30*M.scale + savings J T w.row ≤ purse J g box o T w + extraAt J box w f d

theorem Signal.agree (s : Signal J p a₀ f₀ f₁ a b) (w : p.Next q)
    (e : q.key (key f₀) = q.key (key f₁)) : q.Agrees (key f₁) a := by
  by_cases h : Present R a
  · exact ((s.some h).agree.later w).as e
  rw [absent_zero s.source.pure.1 h]
  exact Cut.Tag.vanish (fun _ _ _ => rfl)

theorem Signal.condition (s : Signal J p a₀ f₀ f₁ a b) (w : p.Next o)
    (e : o.key (key f₀) = o.key (key f₁)) (u : idOf f₀ ≠ idOf f₁)
    (r : M.bank o T) (c : M.allow o T (key f₁))
    (x : Deferred J o T f₀) (d : Deferred J o T f₁) (z : ¬Present R a → given J o T f₀) :
    Line.condition J o T f₀ f₁ a := by
  refine ⟨?_,fun h => d.opened x s.right.toExport ((s.some h).next w) u.symm r c e.symm,c⟩
  by_cases h : Present R a
  · exact x.opened d s.source (s.right.next w) u r (White.alias c e.symm) e
  exact z h

theorem margin_same (v : same J.cfg.tall idx f₀ f₁) :
    margin D₀ idx f₀ f₁ = 0 := by rw [margin,←J.height];exact ite_eq_left v

theorem margin_other (v : ¬Back.same J.cfg.tall idx f₀ f₁) :
    margin D₀ idx f₀ f₁ = 30*M.scale := by rw [margin,←J.height];exact ite_eq_right v

theorem Receipt.compare (e : Receipt J g box root L f₀ f₁ a b w₀ w₁ k)
    (s : Signal J w₀.map (box.log w₀.base) f₀ f₁ a b)
    (u : idOf f₀ ≠ idOf f₁) (y : ¬Back.same J.cfg.tall w₀.row f₀ f₁) :
    Compared J g box root L f₀ f₁ a b w₀ w₁ (1+k) := by
  refine ⟨e.ready,e.motion,e.tied,e.saved,s.agree e.lower.next e.tied,?_⟩
  intro o T w r v c x d z
  have h := s.condition (e.lower.next.trans w) (w.link e.tied) u r c x d z
  obtain ⟨f,t⟩ := e.fee s u w r v h
  refine ⟨f,?_⟩
  rw [margin_other y,extraAt];omega

end Line
end NR15.WP

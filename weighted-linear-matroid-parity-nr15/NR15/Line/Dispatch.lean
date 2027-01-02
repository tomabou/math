import NR15.Line.Signal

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

def Point.publish (w : Point M Y) (J : Zone D₀ X) (f d : Film F) (q : Atlas R V A)
    (v : Y) (r : Reply F) : Point M Y :=
  ⟨q,Back.publish J.cfg.tall w.row f d,v,r⟩

structure Receipt (J : Zone D₀ X) (g : Front.Book R V A sens)
    (box : Station D₀ Z Y) (root : ℕ) (L : List (Action F)) (f d : Film F)
    (a b : Col F) (w t : Point M Y) (k : ℕ) : Prop where
  ready : At J g box root L t
  history : History J w.map t.map (box.log w.base) (box.log t.base)
  lower : Seal D₀.start w.map t.map
  tied : t.map.key (key f) = t.map.key (key d)
  saved : Saved J t.map (box.log t.base) d b
  same : t.row.2 = w.row.2
  issued : box.log t.base = updated J (box.log w.base) f d a
  paid : box.paid J w.map t.map w.base t.base f d a k
  falls : quota J.cfg g t.row < quota J.cfg g w.row

theorem Receipt.motion (e : Receipt J g box root L f₀ f₁ a b w₀ w₁ k) (i : ℕ) :
    Motion J box w₀ w₁ i := by
  refine ⟨e.history,?_,?_,fun _ _ _ _ => e.lower.slot⟩
  · intro j u;dsimp only [active,anchor];rw [e.same];exact ⟨u,rfl⟩
  intro j _;rw [active,active,e.same]

theorem Signal.advance (s : Signal J p a₀ f₀ f₁ a b) (v : Seal D₀.start p q)
    (e : idOf f₀ ≠ idOf f₁) :
    History J p q a₀ (updated J a₀ f₀ f₁ a) ∧
    Saved J q (updated J a₀ f₀ f₁ a) f₁ b := by
  classical
  rw [updated]
  split
  next l =>
    exact ⟨History.dispatch v (s.some l) s.right,((s.some l).dispatched s.right e v.next).1⟩
  next l =>
    have h : Kept J p a₀ f₁ b := by_contra fun u => l (s.active u).1
    exact ⟨.only (v.up J.gap),⟨s.right.next v.next,h.later v.next (.refl _)⟩⟩

theorem Lab.dispatch (h₀ : Lab J g chan box tariff) (e : At J g box root L w₀)
    (s : Signal J w₀.map (box.log w₀.base) f₀ f₁ a b)
    (x : idOf f₀ ∈ g.domain) (d : idOf f₁ ∈ g.domain)
    (v : ¬same J.cfg.tall w₀.row f₀ f₁) (deck : Deck F) (l : List (Job F)) :
    (∃ w k, March sens J tariff chan box deck w₀ (testPair f₀ f₁ :: l) w l (1+k) ∧
      Receipt J g box root L f₀ f₁ a b w₀ w k) ∨
    (∃ q k, Strike sens J tariff chan box deck w₀ (testPair f₀ f₁ :: l) q root L a b (1+k) ∧
      w₀.map.Next q ∧ box.Won w₀.map q w₀.base (J.head f₀) (J.head f₁) a b k) := by
  have u : idOf f₀ ≠ idOf f₁ := fun t => v (congrArg (Heap.label J.cfg.tall w₀.row.1) t)
  rcases h₀.port.compare e.ok (s.send u) e.desk with ⟨q,y,r,k,c,w,z,t,ok,m,fee⟩|⟨q,y,r,k,c,w,z,t⟩
  · let pt := w₀.publish J f₀ f₁ q y r
    have h := s.advance w u
    rw [←m] at h
    have a := e.dir.advance h.1
    have p : q.key (serial J.cfg (idOf f₀)) = q.key (serial J.cfg (idOf f₁)) := by
      rw [J.serial,J.serial,←s.source.named,←s.right.named];exact z
    refine .inl ⟨pt,k,h₀.diffStep v c l deck,⟨ok,⟨a.sent.merge x d p,a.kept⟩,t⟩,
      h.1,w,z,h.2,rfl,m,fee,e.dir.sent.falls x d v⟩
  exact .inr ⟨q,k,⟨_,_,_,_,h₀.diffStep v c l deck,z⟩,w,t⟩

end Line
end NR15.WP

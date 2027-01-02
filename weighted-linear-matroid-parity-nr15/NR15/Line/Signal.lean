import NR15.Line.Motion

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

def Point.reset (w : Point M Y) (p : Atlas R V A) : Point M Y := {w with map := p}

structure Init (J : Zone D₀ X) (p q : Atlas R V A) (i : ℕ) : Prop where
  top : Seal J.top.start p q
  low : Apart D₀.start p q
  key : q.key = p.key
  free : ∀ j, j < M.tickets → j ≠ i → Slot D₀ p j → Slot D₀ q j

theorem Init.refl : Init J p p i := ⟨.refl ..,.refl ..,rfl,fun _ _ _ => id⟩

theorem Init.go (v : Init J w₀.map p i) :
    Motion J box w₀ (w₀.reset p) i :=
  ⟨.only v.top,.refl _,fun _ _ => rfl,fun j m n _ => v.free j m n⟩

theorem At.reset (e : At J g box root L w₀) (h : Handling J chan box)
    (v : Init J w₀.map p i) : At J g box root L (w₀.reset p) :=
  ⟨h.later e.ok v.low,e.dir.advance (.only v.top),Desk.refresh e.desk v.key⟩

theorem Pending.reset (e : Pending J p a₀ f₀ a) (v : Init J p q i) :
    Pending J q a₀ f₀ a := by
  refine ⟨e.next v.top.next,?_⟩
  intro t
  rw [Solo,v.key]
  exact e.exclusive fun w => t (w.later v.top.next (.refl _))

theorem assignName (x : Export J f₀ a) (h : Slot D₀ p (idOf f₀)) (l : D₀.cut ≤ idOf f₀)
    (b : Col F) : ∃ q, Init J p q (idOf f₀) ∧ q.Agrees (key f₀) b ∧ Solo q (key f₀) := by
  rw [x.named]
  have u := J.interval l x.small
  obtain ⟨q,e,r,s,t,f⟩ := activate (h l) b u.1 u.2
  refine ⟨q,⟨e,r,s,?_⟩,t,by rw [Solo,s];exact (h l).1⟩
  intro j m n y a
  exact f _ (fun z => n (D₀.inj m x.small z)) (y a)

theorem propose (x : Export J f₀ a) (h : Slot D₀ p (idOf f₀))
    (v : Present R a) (e : Log.Valid D₀ p a₀) :
    ∃ q, Init J p q (idOf f₀) ∧ Pending J q a₀ f₀ a := by
  rcases lt_or_ge (idOf f₀) D₀.cut with l|l
  · obtain ⟨m,t⟩ := x.before l
    refine ⟨p,.refl,⟨⟨x,v,?_,e.old l⟩,fun n => (n (.inl l)).elim⟩⟩
    rw [x.named,Level.real l,←t];exact p.agrees m
  obtain ⟨q,y,u,s⟩ := assignName x h l a
  exact ⟨q,y,⟨⟨x,v,u,fun r => (e.free (h l) r).elim⟩,fun _ => s⟩⟩

/-- The query's outward left letter can have empty support.
Its reserved name then takes the nonzero right tag. -/
structure Signal (J : Zone D₀ X) (p : Atlas R V A) (l : Log F)
    (x d : Film F) (a b : Col F) : Prop where
  right : Pending J p l d b
  source : Export J x a
  some : Present R a → Pending J p l x a
  none : ¬Present R a → p.Agrees (key x) b
  known : l.Same (J.head x)
  active : ¬Kept J p l d b → Present R a ∧ p.key (key x) ≠ p.key (key d)

theorem Signal.send (y : Signal J p a₀ f₀ f₁ a b) (e : idOf f₀ ≠ idOf f₁) :
    Seek J p a₀ f₀ f₁ a b :=
  ⟨y.right.toTarget,y.source,fun h => (y.some h).agree,y.none,y.known,e⟩

theorem Signal.saved (e : Saved J p a₀ f₀ a) (t : Pending J p a₀ f₁ b) :
    Signal J p a₀ f₀ f₁ a b :=
  ⟨t,e.toExport,fun _ => e.pending,fun n => (n e.live).elim,e.matchLog,
    fun u => ⟨e.live,t.other u e⟩⟩

end Line
end NR15.WP

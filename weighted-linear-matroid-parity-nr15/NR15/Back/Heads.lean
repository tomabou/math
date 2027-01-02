import NR15.Back.Film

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

namespace Back
open Front (Book Fit Chief Query Step Sync)
variable {g : Book R V A sens} {s₀ s₁ s₂ : Front.State F X}
  {r₂ : Reply F} {test₀ : Measure.Answer F} {z₀ z₁ z₂ : Z × Hub F}
  {m₀ m₁ : Msg F} {base₀ : ℕ}
variable {f₀ f₁ f₂ : Film F}

structure Ready (g : Book R V A sens) : Prop where
  shown : ∀ i ∈ g.domain, g.hi ≤ i → Shown (col (g.file i).1) g.hi (g.val i)

/-- A locally known film. Its nominal slot and the actual vector
may differ during a loan. -/
structure Carries (g : Book R V A sens) (f : Film F) (i : ℕ) (a : Col F) : Prop where
  ticket : idOf f = i
  ink : Back.ink f = g.ink i
  read : FilmAt g f a
  loc : i < g.lo → g.val i = a
  mem : i ∈ g.domain

structure ClearFilm (g : Book R V A sens) (f : Film F) (i : ℕ) (a : Col F) : Prop
    extends Carries g f i a where
  now : Visible g f a

def Warm (g : Book R V A sens) (i : ℕ) (x : Head F) :=
  ticket x = i ∧ name x = g.tag i ∧ kind x = g.ink i ∧
  (g.lo ≤ i → Shown (col x) g.hi (g.val i))

def fed (g : Book R V A sens) (i : ℕ) := sideCol g.hi (g.file i).1
def full (g : Book R V A sens) (x : Head F) := main g.lo g.hi x

theorem Ready.input (v : Ready g) (h : i ∈ g.domain) :
    Carries g (fed g i) i (g.val i) := by
  unfold fed sideCol
  rw [g.code _ h]
  split
  next l =>
    have e : idOf (dormant (g.file i).1) = i := g.code _ h
    refine ⟨e,rfl,.inl ⟨?_,?_,?_,rfl⟩,fun _ => rfl,h⟩ <;> rw [e] <;> assumption
  next l =>
    exact ⟨g.code _ h,rfl,.inr ⟨v.shown _ h (not_lt.mp l),rfl,g.window.le⟩,
      fun _ => rfl,h⟩

theorem Warm.input (v : Warm g i x₁) (h : i ∈ g.domain) :
    ClearFilm g (full g x₁) i (g.val i) := by
  unfold full main
  rw [v.1]
  split
  next l =>
    have e : idOf (dormant x₁) = i := v.1
    have t : Nominal g (dormant x₁) (g.val i) := by
      refine ⟨?_,?_,?_,rfl⟩ <;> rw [e]
      · exact h
      · exact l.trans_le g.window.le
    exact ⟨⟨e,v.2.2.1,.inl t,fun _ => rfl,h⟩,.inl ⟨t,e.symm ▸ l⟩⟩
  next l =>
    have t : Raw g (loaded x₁ g.hi) (g.val i) :=
      ⟨v.2.2.2 (not_lt.mp l),rfl,g.window.le⟩
    exact ⟨⟨v.1,v.2.2.1,.inr t,fun _ => rfl,h⟩,.inr t⟩

theorem Carries.short (v : Carries g f₀ i a) (h : g.lo ≤ k)
    (e : Visible g f₀ a) : ClearFilm g (short f₀ k) i (cap k a) := by
  have p := e.short h
  refine ⟨⟨v.ticket,v.ink,p.used,?_,v.mem⟩,p⟩
  intro l
  rw [← v.loc l,restricted (g.mono _ v.mem).1
    ((Book.small v.mem).up (l.le.trans h))]

theorem ClearFilm.raw (h : ClearFilm g f₀ i a) (l : g.lo ≤ i) :
    Raw g f₀ a :=
  h.now.resolve_left fun t => l.not_gt (h.ticket ▸ t.2)

theorem ClearFilm.short (h : ClearFilm g f₀ i a) (l : g.lo ≤ k) :
    ClearFilm g (short f₀ k) i (cap k a) := h.toCarries.short l h.now

theorem Ready.key (_v : i ∈ g.domain) : key (fed g i) = g.tag i := by
  unfold fed sideCol;split <;> rfl

theorem Warm.key (v : Warm g i x₁) : key (full g x₁) = g.tag i := by
  unfold full main;split <;> exact v.2.1

end Back
end NR15.WP

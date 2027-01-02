import NR15.Line.Zone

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

structure Export (J : Zone D₀ X) (x : Film F) (a : Col F) : Prop where
  small : idOf x < M.tickets
  named : key x = D₀.key (idOf x)
  color : ink x = M.ink (idOf x)
  before : idOf x < D₀.cut → idOf x ∈ V ∧ A (idOf x) = a
  direct : lazy x = true → idOf x < J.top.cut ∧ idOf x ∈ V ∧ cap D₀.cut (A (idOf x)) = a
  actual : lazy x = false → Shown (data x) D₀.cut a
  pure : Only R M.hue a (M.ink (idOf x))
  low : Short R a D₀.cut

namespace Export
variable (e : Export J f₀ a)
include e

theorem shown (h : D₀.cut ≤ idOf f₀) : Shown (J.fill f₀) D₀.cut a := by
  rw [Zone.fill,ite_eq_right h.not_gt]
  split
  next u =>
    obtain ⟨l,v,w⟩ := e.direct u
    have t := J.cols _ v h l
    exact ⟨t.cells.symm ▸ t,by rw [t.cells,w]⟩
  next u => exact e.actual (Bool.eq_false_iff.mpr u)

theorem letter (t : p.Agrees (key f₀) a) (v : Present R a) :
    Letter D₀ p (J.head f₀) a := by
  rw [e.named] at t
  exact ⟨e.small,rfl,rfl,e.before,e.shown,v,e.pure,e.low,t⟩

theorem number : key f₀ < M.names := by rw [e.named];exact D₀.lt e.small
theorem empty (t : ¬Present R a) : D₀.cut ≤ idOf f₀ := by
  by_contra! h
  obtain ⟨m,rfl⟩ := e.before h;exact t (M.dag.live _ m)
end Export

namespace Match
variable (mat : Match J g)
include mat
theorem sent (v : Carries g f₀ i a) (ca : Only R g.hue a (g.ink i)) :
    Export J (J.cfg.target f₀) (cap D₀.cut a) := by
  have nm : idOf (J.cfg.target f₀) = i := v.ticket
  refine ⟨?_,J.serial,?_,?_,?_,?_,?_,cap_short _ _⟩
  · rw [nm];exact mat.bound v.mem
  · rw [nm,← mat.ink];exact v.ink
  · rw [nm,←mat.lo]
    intro l
    have e := g.genuine _ v.mem (l.trans_le g.window.le)
    exact ⟨e.1,by rw [← v.loc l,restricted (g.mono _ v.mem).1
      ((Front.Book.small v.mem).up l.le),e.2.2.2]⟩
  · rw [nm];change lazy f₀ = true → _
    intro h
    rcases v.read with e|e
    · have l := e.early
      rw [v.ticket] at l
      exact ⟨mat.hi ▸ l,(g.genuine _ v.mem l).1,by
        rw [←(g.genuine _ v.mem l).2.2.2,← v.ticket,e.eq]⟩
    simp [e.2.1] at h
  · change lazy f₀ = false → Shown (data f₀) _ _
    intro h
    rcases v.read with e|e
    · simp [e.direct] at h
    have t := e.1.trim D₀.cut
    rw [min_eq_right (mat.lo ▸ e.2.2 : D₀.cut ≤ Back.bound f₀)] at t
    exact t
  rw [nm,←mat.hue,←mat.ink];exact ca.trim _

theorem target (v : Carries g f₀ i a) (ca : Only R g.hue a (g.ink i)) (e : Short R a g.lo) :
    Export J (J.cfg.target f₀) a := by
  have t := mat.sent v ca
  rwa [← mat.lo,restricted ca.1 e] at t
end Match

end Line
end NR15.WP

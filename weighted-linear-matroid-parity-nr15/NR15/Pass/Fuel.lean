import NR15.Pass.Heat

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


def Finance (J : Zone D₀ X) (g : Book R V A sens) (o : Atlas R V A) (T : Caps) :=
  ∀ i ∈ g.domain, g.hi ≤ i → M.charged T i ∧ (M.ink i = true → M.sufficient o T (g.tag i))

def Permission (M : Model R V A) (o : Atlas R V A) (T : Caps) (i u : ℕ) :=
  M.allow o T u ∧ (M.ink i = true → M.sufficient o T u)

def Grant (J : Zone D₀ X) (g : Book R V A sens) (p : Atlas R V A)
    (i u : ℕ) (T : Caps) :=
  ∃ o, p.Next o ∧ M.bank o T ∧ Finance J g o T ∧ Permission M o T i u

theorem Permission.alias (e : Permission M o T i u) (w : o.key u = o.key j) :
    Permission M o T i j :=
  ⟨White.alias e.1 w,fun h => Full.alias (e.2 h) w⟩

theorem Finance.sponsored (e : Finance J g o T) (v : Match J g) : Front.Sponsored g T := by
  intro i y h;rw [v.ink];exact (e _ y h).1

namespace Proofs
variable (v₀' : Match J g)
include v₀'

theorem head (e : Chief g s₀ i) (v : Fit g s₀) (y : i < g.hi) :
    i ∈ leaders V M.old := v₀'.old ▸ e.old v y

theorem real (e : i ∈ g.domain) (y : i < g.hi) : g.tag i = i :=
  (g.genuine _ e y).2.1

theorem lower_paid (e : Chief g s₀ i) (v : Fit g s₀) (x : j ∈ g.domain)
    (w : j < i) (y : i < g.hi) (b : M.bank o T)
    (h : o.key (g.tag i) = o.key (g.tag j)) :
    M.charged T i := by
  rw [real v₀' e.mem y,real v₀' x (w.trans y)] at h
  exact Patron.funds b _ (head v₀' e v y) _ (g.genuine _ x (w.trans y)).1 h w

theorem permit (e : Chief g s₀ i) (v : Fit g s₀) (x : j ∈ g.domain)
    (w : j < i) (b : M.bank o T) (f : Finance J g o T)
    (z : M.allow o T u)
    (h : o.key (g.tag i) = o.key u) (k : o.key (g.tag j) = o.key u) :
    M.charged T i ∧ Permission M o T i u := by
  rcases lt_or_ge i g.hi with l|l
  · have t := lower_paid v₀' e v x w l b (h.trans k.symm)
    rw [real v₀' e.mem l] at h
    exact ⟨t,z,fun y => allowed_full z b (head v₀' e v l) h y t⟩
  have t := f _ e.mem l
  exact ⟨t.1,z,fun y => Full.alias (t.2 y) h⟩

theorem order (v : Order g s₀ i j) (e : Sync g s₀ p)
    (x : p.key (g.tag i) = p.key u) (y : p.key (g.tag j) = p.key u)
    (h : Grant J g p k u T) :
    M.charged T (upper s₀ i j) ∧ Grant J g p (upper s₀ i j) u T := by
  obtain ⟨o,t,b,f,a⟩ := h
  obtain ⟨l,r⟩ := v.ties e u x y
  obtain ⟨z,h⟩ := permit v₀' v.top v.fit v.bot.mem v.start.lt b f a.1 (t.link l) (t.link r)
  exact ⟨z,o,t,b,f,h⟩

theorem warm (v : Step g s₀ i j a ref₀ k result)
    (t : p.key (g.tag j) = p.key u) (y : j < g.hi)
    (w : Measure.coeff result ≠ 0) (h : Grant J g p i u T) : M.charged T j := by
  obtain ⟨o,z,b,f,c⟩ := h
  rw [real v₀' v.little.mem y] at t
  have x := head v₀' v.little v.fit y
  cases l : M.ink j
  · rw [Model.charged,l]; exact c.1 _ x (z.link t) l
  have r := v.common w
  rw [v₀'.ink,l] at r
  exact c.2 r _ x (z.link t)
end Proofs

end Pass
end NR15.WP

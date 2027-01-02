import NR15.WP.Tree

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

namespace Front
open WP.Union

open Stack
variable {s₀ s₁ s₂ : State F X} {job : Job F} {w₀ : Word F X} {d₁ : Queue F} {m₀ : Msg F}
  {result : Measure.Answer F} {l₀ l₁ l₂ : List (Job F)}

variable {mode : Mode X} {ρ K : ℝ} {bound : Rate (State F X)}
  {y₁ y₂ : Z × Hub F}

variable {g : Book R V A sens} {u₀ u₁ u₂ : ℕ}
open Measure (row reverse trim secondVal)
/-- Every local identification has a witness in the global partition.
The global partition can contain additional identifications. -/
structure Sync (g : Book R V A sens) (s : State F X) (p : Atlas R V A) : Prop where
  fit : Fit g s
  named : ∀ i ∈ g.domain, p.Agrees (g.tag i) (g.val i)
  equal : ∀ i ∈ g.domain, p.key (g.tag (minId s i)) = p.key (g.tag i)

namespace Sync
variable (e : Sync g s₀ p)
include e
theorem later (v : p.Next q) : Sync g s₀ q :=
  ⟨e.fit,fun i h => (e.named i h).later v,fun i h => v.link (e.equal i h)⟩

theorem includes (h : j ∈ g.domain) : Includes p g.zone (label s₀) j (g.tag j) := by
  intro i w a
  have r := Book.index w
  have y := (e.fit.labels r h).mp a
  rw [← (g.halt _ (g.window.sub w) (mem_pane.mp w).2.2).1]
  exact (e.equal _ r).symm.trans ((congrArg (fun k => p.key (g.tag k)) y).trans (e.equal _ h))

theorem owner (l : i ∈ g.domain) :
    p.Agrees (g.tag (minId s₀ i)) (g.val i) :=
  (e.named i l).as (e.equal i l).symm

theorem merge (a : i ∈ g.domain) (b : j ∈ g.domain)
    (r : p.key (g.tag i) = p.key (g.tag j)) : Sync g (merge s₀ i j) p := by
  refine ⟨e.fit.merge a b,e.named,?_⟩
  intro k h
  have m : p.key (g.tag (min (minId s₀ i) (minId s₀ j))) = p.key (g.tag i) := by
    rcases min_choice (minId s₀ i) (minId s₀ j) with u|u <;> rw [u]
    · exact e.equal _ a
    exact (e.equal _ b).trans r.symm
  rw [e.fit.alias a b h]
  split
  next v =>
    rw [m,← e.equal _ h]
    rcases v with t|t <;> rw [t]
    · exact (e.equal _ a).symm
    exact r.trans (e.equal _ b).symm
  exact e.equal _ h
end Sync

theorem Order.ties (e : Order g s₀ i j) (f : Sync g s₀ p) (k : ℕ)
    (u : p.key (g.tag i) = p.key k) (v : p.key (g.tag j) = p.key k) :
    p.key (g.tag (upper s₀ i j)) = p.key k ∧ p.key (g.tag (lower s₀ i j)) = p.key k := by
  have x := (f.equal i e.a).trans u
  have y := (f.equal j e.b).trans v
  rcases e.orient with z|z <;> rw [z.1,z.2]
  · exact ⟨x,y⟩
  exact ⟨y,x⟩

def InClass (g : Book R V A sens) (p : Atlas R V A) (j : ℕ) (a : Col F) (u : ℕ) :=
  p.key (g.tag j) = p.key u ∧ p.Agrees u a

theorem Order.enter (e : Order g s₀ i j) (f : Sync g s₀ p)
    (u : p.key (g.tag i) = p.key m) (v : p.key (g.tag j) = p.key m) :
    InClass g p (lower s₀ i j) (g.val (upper s₀ i j)) m := by
  have y := e.ties f m u v
  exact ⟨y.2,(f.named _ e.top.mem).as y.1⟩

theorem Order.back (e : Order g s₀ i j) (f : Sync g s₀ p)
    (u : p.key (g.tag i) = p.key m) (v : p.key (g.tag j) = p.key m)
    (h : Sync g s₁ p) : Sync g (finish s₀ s₁ i j) p := by
  have r := e.ties f m u v
  exact h.merge e.top.mem e.bot.mem (r.1.trans r.2.symm)

end Front
end NR15.WP

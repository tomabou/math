import NR15.Back.Survey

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
variable {cfg₀ : Settings F X} {idx idx₁ idx₂ : Index F} {pin : Union.Pin} {ac : Request F} {sc : Scan F X}

theorem at_tip (z : j ∈ g.zone) (y : a j ≠ 0)
    (l : Short R b g.lo) (e : Present R b) :
    Fork R V (cap (j+1) a) b j := by
  have d := (mem_pane.mp z).2.1
  refine ⟨?_,(mem_pane.mp z).1,g.window.sub z,by simpa [cap],l _ (mem_pane.mp z).1 d,e⟩
  exact fun r v h => ⟨cap_short _ _ r v h,l _ v (d.trans h.le)⟩

structure Touch (g : Book R V A sens) (p : Atlas R V A) (a b : Col F)
    (d : Film F) (j : ℕ) : Prop where
  fork : Fork R V (cap (j+1) a) b j
  agree : p.Agrees (key d) b
  trim : ∀ z ∈ R, z ∉ (p.group (key d)).part → a z = cap (j+1) a z

theorem Touch.later (e : Touch g p a b f₀ j) (w : p.Next q) : Touch g q a b f₀ j :=
  ⟨e.fork,e.agree.later w,fun l h t => e.trim l h (fun z => t (w.grows _ z))⟩

def pairAct (F : Type) [Field F] (j : ℕ) := hold j (direct F j)

theorem Touch.up (e : Touch g p a b f₀ j)
    (t : Hit n conf root (L ++ [Atlas.take F j] ++ [pairAct F j]) p r₀ c b)
    (w : p.Agrees j c) : Hit n conf root L p r₀ a b := by
  have l := e.fork.transit
  have h := t.restore g.dag w (p.agrees l) (g.dag.live _ l)
    (fun _ y => read_direct g.dag l y)
  exact ((h.pivot e.fork g.dag).swap.alter g.dag e.agree e.trim).swap

theorem Touch.award (e : Touch g p a b f₀ j) (w : p.Agrees j c)
    (a₀ : Award R V A g.old g.color T u a b) (m : j ≤ u) :
    Award R V A g.old g.color T j c b := by
  have l := e.fork.transit
  have z : Award R V A g.old g.color T u b (cap (j+1) a) :=
    Award.relate a₀.swap g.dag e.agree e.agree e.fork.live e.trim
  exact fun {_} => Award.restore (Award.pivot z.swap g.dag g.heads e.fork m) g.dag (g.dag.live _ l)
    ((p.agrees l).miss w)

theorem Past.win (v : Past g p f₀ i 0 a) (h : Only R g.hue a (g.ink i))
    (r : Short R a g.hi) (w : p.Agrees (key f₀) b)
    (t : Hit n conf root L p r₀ (cap g.lo a) b) : Hit n conf root L p r₀ a b :=
  (t.swap.alter g.dag w (v.final h r)).swap

theorem Past.fail (v : Past g p f₀ i 0 a) (h : Only R g.hue a (g.ink i))
    (r : Short R a g.hi) (w : p.Agrees (key f₀) (cap g.lo a)) :
    p.Agrees (key f₀) a :=
  Cut.Tag.change w (v.final h r)

theorem Past.award (v : Past g p f₀ i 0 a) (h : Only R g.hue a (g.ink i))
    (r : Short R a g.hi) (w : p.Agrees (key f₀) b) (b₀ : Present R b)
    (e : Award R V A g.old g.color T u a b) :
    Award R V A g.old g.color T u (cap g.lo a) b :=
  Award.swap (Award.relate e.swap g.dag w w b₀ (v.final h r))

end Back
end NR15.WP

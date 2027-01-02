import NR15.WP.Sync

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
theorem Step.trimmed (e : Step g s₀ i j a ref₀ k result) (f : Sync g s₀ p)
    (q : InClass g p j a u) : p.Agrees u (trim result a) :=
  Cut.Tag.change q.2 (e.agree ((f.includes e.little.mem).alias q.1))

theorem sub_force (h : Fork R V a b i) (w : i ∈ g.zone) (x : p.Agrees u a)
    (y : p.Agrees u b) : p.key (g.tag i) = p.key u := by
  have e := Cut.Tag.force x y g.dag h.row h.left h.right h.live
    (fun l z t => (h.ends l z t).2)
  rw [(g.halt _ h.transit (mem_pane.mp w).2.2).1]
  exact (Atlas.mem_iff.mp e).2

theorem Turn.force (e : Turn g s₀ i j a ref₀ k result) (f : Sync g s₀ p)
    (q : InClass g p j a u) : p.key (g.tag (row result)) = p.key u :=
  sub_force e.cut.1 e.mem (e.trimmed f q) ((f.named _ e.little.mem).as q.1)

theorem Direct.forced (e : Direct g s₀ i j a ref₀ k result) (f : Sync g s₀ p)
    (q : InClass g p j a u) :
    p.key (g.tag (row result)) = p.key u ∧
    InClass g p (minId s₀ (row result)) (secondVal result a (g.val j)) u := by
  have w := (f.named _ e.little.mem).as q.1
  have d : p.Agrees u (secondVal result a (g.val j)) :=
    Cut.Tag.sub (e.trimmed f q) w _
  have y := sub_force e.cut.1 e.mem w d
  exact ⟨y,(f.equal _ (Book.index e.mem)).trans y,d⟩

/-- All local representatives retired in a skipped subtree are paid
by the one certificate that made the shortcut possible. -/
structure Group (g : Book R V A sens) (s t : State F X) (p : Atlas R V A) (u : ℕ) : Prop where
  sync : Sync g t p
  retired : ∀ l ∈ standing g s, l ∉ standing g t → p.key (g.tag l) = p.key u

theorem Group.refl (v : Sync g s₀ p) (u) : Group g s₀ s₀ p u :=
  ⟨v,fun _ h e => False.elim (e h)⟩

theorem Group.chain (e : Group g s₀ s₁ p u) (v : Group g s₁ s₂ p u) :
    Group g s₀ s₂ p u := by
  refine ⟨v.sync,fun l w t => ?_⟩
  by_cases z : l ∈ standing g s₁
  · exact v.retired _ z t
  exact e.retired _ w z

theorem Group.close (e : Group g s₀ s₁ p u) (v : Order g s₀ i j) (f : Sync g s₀ p)
    (a : p.key (g.tag i) = p.key u) (b : p.key (g.tag j) = p.key u) :
    Group g s₀ (finish s₀ s₁ i j) p u := by
  have r := v.ties f _ a b
  have h := v.back f a b e.sync
  refine e.chain ⟨h,?_⟩
  intro l w t
  have m := (Chief.equiv e.sync.fit).mpr w
  have z : minId (finish s₀ s₁ i j) l ≠ l :=
    fun y => t ((Chief.equiv h.fit).mp ⟨m.mem,y⟩)
  rw [finish,e.sync.fit.alias v.top.mem v.bot.mem m.mem] at z
  split at z
  next k =>
    rw [← e.sync.equal _ m.mem]
    rcases k with k|k <;> rw [k]
    · exact (e.sync.equal _ v.top.mem).trans r.1
    exact (e.sync.equal _ v.bot.mem).trans r.2
  exact False.elim (z m.fixed)

theorem Tree.bypass (t : Tree g s₀ i j a ref₀ k s₁)
    (v : Sync g s₀ p) (q : InClass g p j a u) : Group g s₀ s₁ p u := by
  induction t with
  | leaf w _ => exact .refl v u
  | rev w _ r _ ih₁ ih₂ =>
    have x := w.force v q
    have p₁ := (ih₁ v (w.order.enter v x q.1)).close w.order v x q.1
    exact p₁.chain (ih₂ p₁.sync ⟨(p₁.sync.equal _ r.order.a).trans x,q.2⟩)
  | fwd w _ r _ ih₁ ih₂ =>
    obtain ⟨x,c⟩ := w.forced v q
    have p₁ := ih₁ v c
    have ord := w.order r
    exact p₁.chain ((ih₂ p₁.sync (ord.enter p₁.sync x q.1)).close ord p₁.sync x q.1)

end Front
end NR15.WP

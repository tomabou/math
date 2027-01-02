import NR15.WP.Book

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
/-- Shape and ownership of a state, including isolation of unused tickets. -/
structure Fit (g : Book R V A sens) (s : State F X) : Prop where
  mode : s.1 = g.env
  table : cell s = g.file
  sure : Union.Valid g.count (depth s) (dsu s)
  present : ∀ i ∈ g.domain, minId s i ∈ g.domain
  spare : ∀ i < g.count, i ∉ g.domain → minId s i = i
  roots : ∀ i ∈ V, i < g.hi → minId s (g.old i) = minId s i

theorem Fit.heads (v : Fit g s₀) : Heads g.domain (minId s₀) :=
  ⟨v.present,fun i e => lead_eq (v.sure.eq _ (g.bound i e)),
    fun _ e => v.sure.low _ (g.bound _ e)⟩

structure Chief (g : Book R V A sens) (s : State F X) (i : ℕ) : Prop where
  mem : i ∈ g.domain
  fixed : minId s i = i

theorem Fit.chief (v : Fit g s₀) (e : i ∈ g.domain) : Chief g s₀ (minId s₀ i) :=
  ⟨v.present _ e,v.heads.fixed _ e⟩

theorem Chief.equiv (f : Fit g s₀) : Chief g s₀ i ↔ i ∈ leaders g.domain (minId s₀) := by
  rw [f.heads.leaders_iff]
  exact ⟨fun e => ⟨e.mem,e.fixed⟩,fun e => ⟨e.1,e.2⟩⟩

theorem Chief.original (e : Chief g s₀ i) (f : Fit g s₀) (l : i < g.hi) :
    g.old i = i := by
  have a := (g.genuine _ e.mem l).1
  apply le_antisymm (g.heads.low _ a)
  have w := f.heads.low _ (g.past i a l)
  rwa [f.roots i a l,e.fixed] at w

theorem Chief.old (e : Chief g s₀ i) (f : Fit g s₀) (l : i < g.hi) :
    i ∈ leaders V g.old :=
  g.heads.leaders_iff.mpr ⟨(g.genuine i e.mem l).1,e.original f l⟩

theorem Fit.labels (f : Fit g s₀) (e : i ∈ g.domain) (r : j ∈ g.domain) :
    label s₀ i = label s₀ j ↔ minId s₀ i = minId s₀ j :=
  f.sure.same (g.bound i e) (g.bound j r)

theorem Fit.target (f : Fit g s₀) : Front.target s₀ i = g.target i := by
  simp only [Front.target,Book.target,limit,Book.hi,atId,f.table,f.mode];rfl

theorem Fit.ink (f : Fit g s₀) : tone s₀ i = g.ink i := by
  rw [tone,atId,f.table];rfl

theorem Fit.key (f : Fit g s₀) : keyAt s₀ i = g.tag i := by
  rw [keyAt,atId,f.table];rfl

theorem Fit.tip (f : Fit g s₀) : Front.tip s₀ i = (g.file i).2 := by
  rw [Front.tip,f.table]

theorem Fit.panel (f : Fit g s₀) : Front.panel s₀ (tone s₀ i) = g.panel i := by
  rw [Front.panel,f.ink,slab,f.mode];rfl

theorem Fit.weight (f : Fit g s₀) : Front.weight s₀ i = g.weight i :=
  congrArg Prod.fst f.panel

theorem Fit.rate (f : Fit g s₀) : Front.rate s₀ = g.amt :=
  congrArg (fun m : Mode X => m.1.1.2) f.mode

theorem Fit.alias (f : Fit g s₀) (e : i ∈ g.domain) (d : j ∈ g.domain)
    (r : k ∈ g.domain) : minId (merge s₀ i j) k =
    if minId s₀ k = minId s₀ i ∨ minId s₀ k = minId s₀ j then
      min (minId s₀ i) (minId s₀ j) else minId s₀ k := by
  simp only [← f.labels r e,← f.labels r d]
  split
  next u => exact f.sure.linked (g.bound _ e) (g.bound _ d) (g.bound _ r) u
  next u => exact f.sure.apart (g.bound _ e) (g.bound _ d) (g.bound _ r) u

theorem Fit.coarser (f : Fit g s₀) (e : i ∈ g.domain) (d : j ∈ g.domain) :
    Coarsens g.domain (minId s₀) (minId (merge s₀ i j)) := by
  intro k z l t u
  rw [f.alias e d z,f.alias e d t,u]

theorem Fit.merge (f : Fit g s₀) (e : i ∈ g.domain) (d : j ∈ g.domain) :
    Fit g (merge s₀ i j) := by
  refine ⟨f.mode,f.table,f.sure.join (g.bound _ e) (g.bound _ d),?_,?_,?_⟩
  · intro k z
    rw [f.alias e d z]
    split
    · rcases min_choice (minId s₀ i) (minId s₀ j) with t|t <;> rw [t] <;> apply f.present <;> assumption
    exact f.present _ z
  · intro k z w
    have b (l : ℕ) (a : l ∈ g.domain) : label s₀ k ≠ label s₀ l := by
      intro eq
      have t : minId s₀ l = k := (lead_eq eq.symm).trans (f.spare k z w)
      exact w (t ▸ f.present l a)
    exact (f.sure.apart (g.bound i e) (g.bound j d) z
      (not_or.mpr ⟨b i e,b j d⟩)).trans (f.spare k z w)
  · exact fun k z w => f.coarser e d _ (g.past _ z w) _ (g.tiles _ z w) (f.roots k z w)

end Front
end NR15.WP

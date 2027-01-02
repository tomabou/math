import NR53.InitLabPeriodExpandedPins
import NR53.InitLabPeriodSurroundPrice
import NR53.InitLabPeriodStripAt
import NR53.WideLabUpperLabels
import NR53.WideLabUpperSupport
import NR53.MerlinCastActual
import NR53.InitLabPeriodInPort
import NR53.WideLabUpperLasting
import NR53.OrioleRootExterior
import NR53.InitLabPeriodRealNames
import NR53.InitLabPeriodExpandedDepot
import NR53.RedstartSurface

/-! Removing the one inserted marker restores the base fees. Coordinates outside the represented part have empty stacks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Restart
variable {Ω : Form F (Fin n → F)} {i₂ : Fin n} {u₀ : Mem F} {i₀ : ↥S}
namespace Bound

namespace Expanded
variable (z : Expanded τ x X root p P B Ω f G)

include z

theorem fees_read (a : Restart.Marks τ u₀) (g : UniformGate τ x.rows)
    (h : c.1.1.1 = n) (u : c.virtual = mask) :
    leafPrice n (c.strip (deposited n x mask len (Branched.start (Restart.depot x b u₀) 0))) =
      origins x n := by
  let y := Branched.start (Restart.depot x b u₀) 0
  have t : piles n (c.strip (deposited n x mask len y)) = piles n y := by
    rw [show piles n y = x.pile n x.count from z.decode]
    funext i
    rw [Stock.strip_at h,deposited_piles z.size,u]
    exact clipped_cell _ _ _ _ _ _
  rw [← z.prices (b:=b) a g]
  unfold leafPrice
  rw [t]
  rfl

theorem off_leaf (w : Launchpad x τ b real root mask v X)
    (u : c.virtual = mask)
    (d : i ∉ Stock.scope z.hubs (others z.hubs (dummyRow τ))) :
    c.virtual i.val ≠ true ∧ (piles n (deposited n x mask len y) i).2.1 = 0 := by
  rw [z.active] at d
  have q : mask i.val ≠ true := fun e => d (X.hidden_subset ((w.marks _).mp e))
  refine ⟨u.symm ▸ q,?_⟩
  rw [deposited_piles z.size]
  change (anchor mask x.root len i.val (x.pile n x.count i)).2.1 = 0
  rw [anchor,ite_eq_right q,z.external_pile (fun a => d (z.area.symm ▸ a))]
  rfl

end Expanded

/-! Identify the two live coordinates of a visible pair by their current shared key, and transport side and parity. -/
theorem real_pair_values (u : α.Pairs (localName root)) (h : α.uniform s) (e : α.EvenFees π)
    (a : i ∈ α.zone) (t : root j = root i) (d : i ≠ j) :
    s i = s j ∧ (π i + π j) % 2 = 0 := by
  induction α with
  | void => exact a.elim
  | pair k l =>
    change s k = s l at h
    change (π l + π k) % 2 = 0 at e
    rcases a with rfl|rfl
    · have b := (u.2.2 _ (t.trans u.1)).resolve_left d.symm
      subst j
      exact ⟨h,by rw [add_comm];exact e⟩
    have b := (u.2.2 _ (t.trans u.2.1)).resolve_right d.symm
    subst j
    exact ⟨h.symm,e⟩
  | merge _ _ x y =>
    exact Or.elim a (x u.1 h.1 e.1) (y u.2 h.2 e.2)
  | stretchBy _ _ x => exact x u h e a

theorem visible_values (u : Refill.Labels root root X) (h : X.uniform s) (e : X.FitsLeaves π s)
    (a : i ∈ X.zone) (b : i ∉ X.hidden) (t : root j = root i) (d : i ≠ j) :
    s i = s j ∧ (π i + π j) % 2 = 0 := by
  induction X with
  | real α => exact real_pair_values (α:=α) u h e a t d
  | cut => exact (b a).elim
  | merge _ _ x y =>
    rcases a with m|m
    · exact x u.1 h.1 e.1 m (fun q => b (.inl q))
    exact y u.2 h.2 e.2 m (fun q => b (.inr q))
  | rise _ _ x => exact x u h e a b

theorem Launchpad.plain (w : Launchpad x τ b real root mask v X) (a : X.zone = realm τ)
    (h : X.uniform s) (e : X.FitsLeaves π s) :
    Mark.Plain (layout τ) {i | mask i.val = true} π s := by
  intro k d
  have c : (layout τ).leg (k,false) ∈ X.zone := a.symm ▸ (show
    (layout τ).leg (k,false) ∈ realm τ from ⟨_,rfl⟩)
  apply visible_values w.labels h e c (fun b => d ((w.marks _).mpr b))
  · rw [w.agree ((layout τ).leg (k,true)),w.agree ((layout τ).leg (k,false))]
    change root (τ.snd (τ.name (τ.snd (.inl k)))) = root (τ.snd (τ.name (τ.fst (.inl k))))
    simp
  exact fun r => Bool.false_ne_true (congrArg Prod.snd ((layout τ).pair r))

/-! A hidden key identifies exactly one leaf. Its side constraints remain valid under every permitted choice of the new pin. -/
theorem hidden_constraints (u : Refill.Labels root ρ X)
    (a : X.FitsLeaves π s) (g : X.Lasting ρ s) (h : i ∈ X.hidden) :
    ∃ α : Spin.Structure (Fin n), α.zone = Reader.part root (root i) ∧
      (∃ k ∈ α.zone, s k ≠ -1) ∧
      (∀ j ∈ α.zone, ∀ k ∈ α.zone, π j % 2 = π k % 2) ∧
      (∀ k ∈ α.zone, ∃ j ∈ α.zone, edge (root i) k s j ≠ -1) := by
  induction X with
  | real => exact h.elim
  | cut _ α =>
    refine ⟨α,Set.ext (u i h).2,a.1,a.2.1,?_⟩
    intro k m
    rw [← ((u i h).2 k).mp m,(u k m).1]
    exact g _ m
  | merge _ _ x y => exact Or.elim h (x u.1 a.1 g.1) (y u.2 a.2 g.2)
  | rise _ _ x => exact x u a g h

theorem Launchpad.cuts (w : Launchpad x τ b real root mask v X) (m₁ : Marking x n mask len)
    (a : X.FitsLeaves π s) (g : X.Lasting ρ s) (c : ∀ i ∈ X.zone, root i = ρ i) :
    ∃ shape, Mark.Cuts root {i | mask i.val = true} π s shape (fun i => len i.val) := by
  have q (i : Fin n) (d : mask i.val = true) :=
    hidden_constraints (w.labels.congr c) a g ((w.marks i).mp d)
  let shape := fun i : Fin n => if d : mask i.val = true then (q i d).choose else .void
  refine ⟨shape,?_,?_,?_⟩
  · intro i
    change mask i.val = true ↔ mask (root i).val = true
    rw [m₁.uniform i,w.current]
  · intro i d
    refine ⟨?_,m₁.positive i d⟩
    rw [show shape i = (q i d).choose from dite_eq_left d]
    exact (q i d).choose_spec.1
  intro j d m
  obtain ⟨α,h,r⟩ := q j d
  rw [m] at h r
  rw [← h]
  exact r

/-! Restore the visible pair index using the completed keys of every current root. -/
theorem Launchpad.exposed (w : Launchpad x τ b real root mask v X)
    (q : Face x root X E p P B) (w₀ : Marking x n mask len)
    (t : ∀ i, root (root i) = root i) (e : c.virtual = mask) :
    Mark.Exposed (layout τ) root X.zone c := by
  have same (i : Fin n) : c.virtual i.val = c.virtual (root i).val := by
    rw [e,w₀.uniform,w.current]
  refine Mark.exposed t same w.active ?_
  intro i h g j
  constructor
  · intro m
    have d := (linked_upper q.tape.kept w.labels).1 _ h j m
    have z : j ∉ X.hidden := by
      intro y
      apply g
      rw [same i,← m,← same j,e]
      exact (w.marks j).mpr y
    have k : i ∉ X.hidden := fun y => g (e.symm ▸ (w.marks i).mpr y)
    rw [← w.visible _ d z,m,w.visible _ h k]
  intro m
  rw [w.agree j,m,← w.agree i]

/-! Construct the next full trace and visible-pair certification from the written table after a physical reversal. -/
namespace Expanded
variable (z : Expanded τ x X root p P B Ω f G)

section

include z

set_option maxHeartbeats 630000 in
theorem framed (w : Launchpad x τ b real root mask v X)
    (a : Restart.Marks τ u₀) (g : UniformGate τ x.rows)
    (m₁ : Marking x n mask len) (h : c.1.1.1 = n) (u : c.virtual = mask)
    (fix : ∀ i, root (root i) = root i)
    (enc : Flip.Encodes x.table.1 (topForm Ω B) (rowBits n x.rows))
    (un : X.uniform (tones n x.rows)) (last : X.Lasting ρ (tones n x.rows))
    (same : ∀ i ∈ X.zone, root i = ρ i) :
    let y := deposited n x mask len (Branched.start (Restart.depot x b u₀) 0)
    let R := z.hubs
    Stock.Traceable R (others R (dummyRow τ)) y c
      (Bottom.shadesAt (layout τ) c y (Wedge.home R)) b (Bottom.names y)
      (Bottom.readPin n y (Wedge.home R)) (Bottom.refresh (c.strip y) x.table) ∧
    Mark.Exposed (layout τ) (Bottom.readPin n y (Wedge.home R))
      (Stock.scope R (others R (dummyRow τ))) c := by
  intro y R
  have pin : Bottom.readPin n y (Wedge.home R) = root := z.root_name m₁
  have px : leafPrice n (c.strip y) = origins x n := z.fees_read a g h u
  have colour : Front.paint n y.1.1 = tones n x.rows := Restart.paint x b u₀ n
  have s₀ : Stock.columns n y = rowBits n x.rows := Restart.side_eq _ _
  have board : Flip.Encodes x.table.1 (topForm Ω B) (Stock.columns n y) := s₀.symm ▸ enc
  obtain ⟨shape,ok⟩ := w.cuts m₁ z.face.leaves last same
  have k : Stacked R y (outputs f G) := z.staged a g m₁
  have l : Phys.View (topForm Ω B) root (piles n y) (Wedge.home R)
      (Restart.family τ Ω f).B (fun i => Spin.mat B (axis F i)) := z.view m₁
  have sums : ∀ i : Fin n, Pile.Sums i.val (piles n y i) := w.sums
  have extra (i) (d : i ∉ Stock.scope R (others R (dummyRow τ))) :
      c.virtual i.val ≠ true ∧ (piles n y i).2.1 = 0 := z.off_leaf w u d
  constructor
  · apply Bottom.frame (shape:=shape) (span₀:=fun i => len i.val)
      k l board z.gates w.keys h sums (fun i d => (extra i d).1) (fun i d => (extra i d).2)
    · rw [pin,u,px,colour]
      exact ok
    rw [u,px,colour]
    exact w.plain z.area un z.face.leaves
  rw [pin,show Stock.scope R (others R (dummyRow τ)) = X.zone from z.active]
  exact w.exposed z.face m₁ fix u

end

/-! Trimming the current fees leaves precisely the gate source row on the upper graph. -/
section

include z

theorem lit_row :
    eqRow (Restart.family τ Ω f) (Branched.start (Restart.depot x b u₀) 0).1.1 =
      (Restart.family τ Ω f).c := by
  funext i
  by_cases h : dummyRow τ i
  · have e : (Branched.start (Restart.depot x b u₀) 0).1.1.2.1 +
        (Branched.start (Restart.depot x b u₀) 0).1.1.1.2 i.val = 0 := by
      change (0:ℤ) + x.fees i.val = 0
      rw [z.fee,z.quiet _ h,add_zero]
    simp [eqRow,e]
  simp [eqRow,z.gates.offGate _ h]

theorem graph (a : Restart.Marks τ u₀) (g : UniformGate τ x.rows) :
    let y := Branched.start (Restart.depot x b u₀) 0
    EndGraph (startHubs z.hubs y.1.1) (litData y.1.1) (dummyRow τ) (mate τ) := by
  intro y
  let D₀ := Restart.family τ Ω f
  have r : eqRow D₀ y.1.1 = D₀.c := z.lit_row
  refine ⟨(z.stacked a g).root.lit,⟨?_,?_,?_⟩,z.auxiliary.head,?_⟩
  · intro i h j
    change (Front.trimmed D₀ y.1.1.1.2).B i j = 0
    rw [trim_at,z.gates.silent i h j,ite_self]
  · change ∀ i, dummyRow τ i → eqRow D₀ y.1.1 i = 1
    rw [r]
    exact z.gates.onGate
  · change ∀ i, ¬dummyRow τ i → eqRow D₀ y.1.1 i = 0
    rw [r]
    exact z.gates.offGate
  intro i h
  have s := z.auxiliary.single i h
  refine ⟨?_,?_,s.only⟩
  · change eqRow D₀ y.1.1 (z.hubs.hub (z.hubs.ofAxis i)) ≠ 0
    rw [r]
    exact s.input
  intro j
  change (Front.trimmed D₀ y.1.1.1.2).B (z.hubs.hub (z.hubs.ofAxis i)) j = 0
  rw [trim_at,s.null,ite_self]

end

end Expanded

/-! The written gate table enumerates every remaining unit and the physical shelves certify the sparsity condition. -/
section

namespace Expanded
variable (z : Expanded τ x X root p P B Ω f G)
include z

theorem thin :
    let y := Branched.start (Restart.depot x b u₀) 0
    Front.sparse (startHubs z.hubs y.1.1) (litData y.1.1) := by
  intro y
  change Skew.Hubs.Slim z.hubs (side (small n x.rows))
  rw [Restart.side_eq]
  intro k
  have h := (z.part _ k.property).thin.small
  rw [← z.hub_part k] at h
  exact h

end Expanded

variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {τ₁ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n}

theorem Expanded.entrance (z₁ : Expanded τ₁ x X root p P B Ω f G)
    (a : Restart.Marks τ₁ u₀) (g : UniformGate τ₁ x.rows)
    (names : Names (layout τ₁) b)
    (hi : (chosen r a₁.2).Nonempty) (lim : 5*x.rows ≤ opt.1^12) :
    let y := deposited n x mask len (Branched.start (Restart.depot x b u₀) 0)
    Stock.Entrance (startHubs z₁.hubs y.1.1) y (dummyRow τ₁) (mate τ₁) r a₁
      (Units τ₁) b.2.2 opt := by
  intro y
  refine ⟨z₁.graph (b:=b) a g,z₁.thin (b:=b) (u₀:=u₀),Subtype.val_injective,
    unit_inj τ₁,?_,z₁.light,names.one,hi,lim⟩
  intro i
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨gate τ₁ j,⟨j,rfl⟩,mate_gate _ _⟩
  rintro ⟨_,⟨j,rfl⟩,rfl⟩
  exact ⟨j,(mate_gate _ _).symm⟩

end

/-! Common entrance data for the next upper reversal and for the independent optimality argument at the root. -/
section
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {τ₁ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n}

structure Restaged (τ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n)
    (y : Cabinet F) (c : Stock F) (b : Addr) (root : Fin n → Fin n)
    (Y : Tableau F) (opt : ℕ × ℕ × Bool) (Ω : Form F (Fin n → F)) (P : FamilyOut F (Fin n))
    {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} (R : Hubs D₀ V)
    (pieces : V → FamilyOut F (Fin n)) : Prop where
  form : matrixForm D₀.form = Ω
  meaning : Spin.Parallel P (Join pieces (others R (dummyRow τ)))
  stack : Stacked R y pieces
  entry : Stock.Entrance (startHubs R y.1.1) y (dummyRow τ) (mate τ) r a₁ (Units τ) b.2.2 opt
  visible : Mark.Exposed (layout τ) root (Stock.scope R (others R (dummyRow τ))) c
  trace : Stock.Traceable R (others R (dummyRow τ)) y c
    (Mark.color (layout τ) root {i | c.virtual i.val = true} (leafPrice n (c.strip y)))
    b (Bottom.names y) root (Bottom.refresh (c.strip y) Y)
  pin : Bottom.readPin n y (Wedge.home R) = root
  scope : Stock.scope R (others R (dummyRow τ)) = realm τ
  keys : Names (layout τ) b
  gates : AllGates D₀ (dummyRow τ)
  tips : Function.Injective R.tip

end

end Bound

end NR53.Branched.Rescan.Period

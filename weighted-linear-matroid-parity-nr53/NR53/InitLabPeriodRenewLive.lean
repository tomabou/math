import NR53.InitLabPeriodRenewWalk
import NR53.BranchedReset
import NR53.InitLabPeriodArranged
import NR53.InitLabPeriodRenewTree
import NR53.InitLabPeriodStripAt
import NR53.RealTrace
import NR53.OrioleRootOwners
import NR53.InitLabPeriodArmed
import NR53.GrebeReadySaved

/-! Reset only the isolated dummy tips after the last numerical event. The other parts, the primitive matrix, and all stack entries remain attached to the same root. -/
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
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {τ₁ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n}
variable {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ V}
    {pieces : V → FamilyOut F (Fin n)}
    {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {e₀ : ↥(chosen r a₁.2) → Fin n}
    {t₁ : Palette n m} {val₀ : Mem ℕ} {Y₁ : Tableau F}
variable {z₀ : Depot F} {stepCount : ℕ} {ρ₀ : Fin n → ℕ}
    {k₁ : Fin n} {h₁ h₂ g₁ g₂ : Pile F} {π₁ π₂ : ℤ} {a₂ : Bool}
    {u g : Fin n → Pile F} {v₁ : Fin n → Fin n → F}
    {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}

structure Settled {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} (R : Hubs D₀ V)
    (y : Cabinet F) (pieces : V → FamilyOut F (Fin n)) (g : Fin n → Prop)
    (q : Fin n → Fin n) : Prop where
  stack : Stacked R y pieces
  aux : Auxiliary R pieces g q (evalAt n y.1.1.1.2) (Front.paint n y.1.1)
  tips : Function.Injective R.tip
  quiet : ∀ i : Fin n, g i → y.1.1.1.2 i.val = 0
  flat : ∀ i ∈ protectedAxes g q, (y.2 i.val).1 = 0
  clock : y.1.1.2.1 = 0

def resetParts (R : Hubs D₀ V) (pieces : V → FamilyOut F (Fin n))
    (g : Fin n → Prop) (y : Cabinet F) :=
  replaceTips R pieces g (evalAt n (zeroTips y)) (Front.paint n y.1.1)

theorem cleared (a : Portals R y pieces g₀ q₀) (k : Function.Injective R.tip)
    (t : ∀ i ∈ protectedAxes g₀ q₀, (y.2 i.val).1 = 0)
    (v : y.1.1.2.1 = -2*(stepCount:ℤ)) (m₀ : Mem ℕ) :
    Settled R (Branched.start (close y m₀) 0) (resetParts R pieces g₀ y) g₀ q₀ := by
  have h (i : Fin n) : zeroTips y i.val =
      if D₀.c i = 0 then y.1.1.1.2 i.val else 0 := by
    rw [zeroTips,a.stack.root.data.length,tab_in _ _ i.isLt,a.stack.root.data.input]
  have q (i : Fin n) (s : ¬g₀ i) : zeroTips y i.val = y.1.1.1.2 i.val := by
    rw [h,a.gates.offGate _ s,ite_eq_left rfl]
  have z (i : Fin n) (s : g₀ i) : zeroTips y i.val = 0 := by
    rw [h,ite_eq_right (a.nonzero s)]
  have same (i : Fin n) : tint (zeroTips y i.val) = tint (y.1.1.1.2 i.val) := by
    by_cases e : g₀ i
    · apply tint_even (-(stepCount:ℤ))
      rw [z _ e]
      have := a.free i e
      omega
    rw [q _ e]
  have eq : ∀ i, ¬g₀ (Wedge.home R i) →
      evalAt n y.1.1.1.2 i = evalAt n (zeroTips y) i := by
    intro i b
    exact (q i (fun c => b (by rw [Wedge.home,a.head i c]; exact c))).symm
  have flat (i) (b : g₀ (Wedge.home R i)) : (piles n y i).1 = 0 :=
    t _ (protected_of_home a.single i b)
  refine ⟨⟨⟨a.stack.root.data,?_,?_,?_⟩,a.stack.clean,replace_load a.stack.saved eq flat⟩,
    replace_aux a.stack.saved eq flat paint_odd a.gates a.head a.single,k,z,t,rfl⟩
  · change Front.Covers D₀ (zeroTips y)
    intro i j b
    have r : ¬g₀ i := fun e => b (a.gates.silent _ e _)
    have s : ¬g₀ j := fun e => b (by rw [D₀.form.entry,a.gates.silent _ e _,neg_zero])
    rw [q _ r,q _ s]
    exact a.stack.root.pair i j b
  · intro i b
    change (0:ℤ) ≤ 0 + zeroTips y i.val
    rw [z i (by by_contra w;exact b (a.gates.offGate _ w)),zero_add]
  intro i
  exact (same _).trans ((a.stack.root.same i).trans (same _).symm)

/-! The reset frame again exposes exactly the isolated gates and retains the row bound on each group. -/
namespace Settled
variable (a₀ : Settled R y pieces g₀ q₀)

include a₀

theorem graph : EndGraph (startHubs R y.1.1) (litData y.1.1) g₀ q₀ := by
  have r : eqRow D₀ y.1.1 = D₀.c := by
    funext i
    by_cases h : g₀ i
    · simp [eqRow,a₀.clock,a₀.quiet i h]
    simp [eqRow,a₀.aux.gates.offGate _ h]
  refine ⟨a₀.stack.root.lit,⟨?_,?_,?_⟩,a₀.aux.head,?_⟩
  · intro i h j
    change (Front.trimmed D₀ y.1.1.1.2).B i j = 0
    rw [trim_at,a₀.aux.gates.silent i h j,ite_self]
  · change ∀ i, g₀ i → eqRow D₀ y.1.1 i = 1
    rw [r]
    exact a₀.aux.gates.onGate
  · change ∀ i, ¬g₀ i → eqRow D₀ y.1.1 i = 0
    rw [r]
    exact a₀.aux.gates.offGate
  intro i h
  have s := a₀.aux.single i h
  refine ⟨?_,?_,s.only⟩
  · change eqRow D₀ y.1.1 (R.hub (R.ofAxis i)) ≠ 0
    rw [r]
    exact s.input
  intro j
  change (Front.trimmed D₀ y.1.1.1.2).B (R.hub (R.ofAxis i)) j = 0
  rw [trim_at,s.null,ite_self]

theorem thin (p : Arranged n c y) :
    Front.sparse (startHubs R y.1.1) (litData y.1.1) := by
  have w := (arranged_iff a₀.stack.root.data).mp p
  intro k
  exact (w.exactSize k).small

end Settled

/-! The parity equality required for every real pair and every virtual block follows from the current shelf itself, irrespective of how many numerical updates have occurred. -/
theorem paired_even (q : Stacked R y pieces)
    (v : Phys.View E root (piles n y) (Wedge.home R) D₀.B v₁)
    (a : ∀ i, TrueDepth (piles n y i)) (sz : c.1.1.1 = n)
    (eq : root i = root k₁) (flag : c.virtual i.val = c.virtual k₁.val) :
    leafPrice n (c.strip y) i % 2 = leafPrice n (c.strip y) k₁ % 2 := by
  have g := v.covers _ _ eq
  have t : tint (y.1.1.1.2 i.val) = tint (y.1.1.1.2 k₁.val) := by
    rw [← q.root.same i,← q.root.same k₁]
    exact congrArg (fun l : Fin n => tint (y.1.1.1.2 l.val)) g
  have even : y.1.1.1.2 i.val % 2 = y.1.1.1.2 k₁.val % 2 := by
    have a₀ := congrArg Fin.val t
    simp only [tint] at a₀
    omega
  have h : currentPin n (c.strip y) = Wedge.home R := (printed q.root.data).1
  simp only [leafPrice,startPrices,Stock.strip_at sz,h,flag,g]
  exact (paired_view q v a eq).parity _ _ _ _ even

/-! Refresh a casting with the new prices, retaining the same real address map and recomputing virtual owners only on their actual scope. -/
section
open NR53.Branched.UpperFile
variable {ℓ : Layout m S n} {val₁ : Mem ℕ}

theorem renew_casts
    (q : Casts (Mark.mixed m b val₀ root shape span₀) c
      (Mark.color ℓ root K π) π s)
    (l : Names ℓ b) (fixed : ∀ i, root (root i) = root i)
    (owners : ∀ i, val₁ i.val = (isolate J root i).val)
    (inside : ∀ i : Fin n, c.virtual i.val = true → i ∈ J)
    (even : ∀ i k, root i = root k → p i % 2 = p k % 2) :
    Casts (Mark.mixed m b val₁ root shape span₀) c
      (Mark.color ℓ root K p) p s := by
  refine ⟨q.real,fun _ _ t => Mark.exposure l t,?_,q.marks,?_,q.cutShape,?_⟩
  · intro j k t i h e
    have b₁ := q.pair j k t i h e
    have mod := even i j (by rw [← (show root i = j from h),fixed])
    exact ⟨b₁.1,b₁.2.1,by omega⟩
  · intro i u
    have y := Mark.place_virtual (m:=m) (d:=b) owners i
    rw [isolate,ite_eq_left (inside _ u)] at y
    exact y
  intro j a z
  have h := q.cutSide _ a z
  exact ⟨h.1,fun i f k e => even i k ((show root i = j from f).trans
    (show root k = j from e).symm),h.2.2⟩

end

/-! Regenerate the physical launch frame after numerical motion. The board has the same field entries, while prices and names come from the new cabinet. -/
section
variable {ℓ : Layout m S n}

theorem Settled.still (a₀ : Settled R y pieces g₀ q₀)
    (t : ∀ i, TrueDepth (piles n y i)) (i : Fin n)
    (h : i ∉ Stock.scope R (others R g₀)) : (piles n y i).2.1 = 0 := by
  have z : g₀ (Wedge.home R i) := Classical.byContradiction fun e => h e
  exact (t i).head.mp (a₀.flat i (protected_of_home a₀.aux.single i z))

set_option maxHeartbeats 620000 in
theorem OnBoard.frame (a : OnBoard E root y) (q : Settled R y pieces g₀ q₀)
    (z : Casts (Mark.mixed m b val₀ root shape span₀) c
      (Mark.color ℓ root {i | c.virtual i.val = true} π) π (Front.paint n y.1.1))
    (l : Names ℓ b)
    (out : ∀ i ∉ Stock.scope R (others R g₀), c.virtual i.val ≠ true)
    (enc : Flip.Encodes Y₁.1 E (Stock.columns n y))
    (sz : c.1.1.1 = n) (sums : ∀ i, Pile.Sums i.val (piles n y i)) :
    Stock.Traceable R (others R g₀) y c
      (Mark.color ℓ root {i | c.virtual i.val = true} (leafPrice n (c.strip y)))
      b (Bottom.names y) root (Bottom.refresh (c.strip y) Y₁) := by
  obtain ⟨⟨f,v⟩,pin⟩ := a.view q.stack.root.data
  have owners := Bottom.name_spec q.stack.root.data q.aux.gates v
  change ∀ i : Fin n, Bottom.names y i.val =
    (isolate (Stock.scope R (others R g₀)) (Bottom.readPin n y (Wedge.home R)) i).val at owners
  rw [pin] at owners
  have fix : ∀ i, root (root i) = root i := by
    have h : ∀ i, Bottom.readPin n y (Wedge.home R)
      (Bottom.readPin n y (Wedge.home R) i) = Bottom.readPin n y (Wedge.home R) i :=
      Bottom.fixed v
    rwa [pin] at h
  refine ⟨⟨_,q.stack⟩,⟨shape,span₀,renew_casts z l fix owners
    (fun i h => Classical.byContradiction fun e => out i e h) ?_⟩,
    ⟨E,f,v,enc⟩,?_,out,q.still a.good,fix,owners,Bottom.refresh_values q.stack sz sums⟩
  · intro i k e
    apply paired_even q.stack v a.good sz e
    have m : ∀ i, c.virtual i.val = c.virtual (root i).val := z.marks
    exact (m i).trans ((congrArg (fun l : Fin n => c.virtual l.val) e).trans (m k).symm)
  intro i _
  have r := a.pin i
  rw [pointed,q.stack.root.data.hub] at r
  exact r

end

/-! The visible upper scope is exactly the complement of the protected dummy pairs, hence independent of the successive hubs. -/
theorem released_scope
    (head : ∀ i, g₀ i → Wedge.home R i = i)
    (one : ∀ i, g₀ i → SingleGate R (R.ofAxis i) (q₀ i)) :
    Stock.scope R (others R g₀) = (protectedAxes g₀ q₀)ᶜ := by
  ext i
  change ¬g₀ (Wedge.home R i) ↔ i ∉ protectedAxes g₀ q₀
  constructor
  · rintro s ⟨j,h,rfl | rfl⟩
    · exact s ((head _ h).symm ▸ h)
    have l : Wedge.home R (q₀ j) = j := by
      rw [Wedge.home,(one j h).mate.1]
      exact head _ h
    exact s (by rwa [l])
  exact fun y z => y (protected_of_home one _ z)

theorem old_flat
    (p : Stock.Stage R y c t₁ b val₀ root Y₁ g₀ q₀ r a₁ e₀ opt H N d)
    (i : Fin n) (u : i ∈ protectedAxes g₀ q₀) :
    (y.2 i.val).1 = 0 := by
  have z : i ∉ Stock.scope R (others R g₀) := by
    change i ∉ Stock.scope (startHubs R y.1.1) (others (startHubs R y.1.1) g₀)
    rw [released_scope (fun _ h => p.request.display.head _ h)
      (fun _ h => p.request.display.single _ h)]
    exact fun h => h u
  exact (p.display.depth_valid i).head.mpr (p.image.still _ z)

/-! Invariant common to a period entrance, a numerical update, and an upper reversal. The rank parameter bounds the number of rows, while the stronger row inequality follows the current columns. -/
section

theorem row_cap {aux : Mem ℕ}
    (entry : Stock.Entrance R y g₀ q₀ r a₁ e₀ aux opt) :
    5*Fintype.card {i // Stock.columns n y i = true} ≤ opt.1^12 := by
  rw [Stock.sides_count]
  exact (Nat.mul_le_mul_left 5 (Projection.count_rows n y)).trans entry.cap

structure Live (τ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n)
    (y : Cabinet F) (c : Stock F) (b : Addr) (root : Fin n → Fin n)
    (Y : Tableau F) (opt : ℕ × ℕ × Bool) (rank H N d D t : ℕ)
    (ρ : Fin n → ℕ) (old : Cabinet F)
    {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} (R : Hubs D₀ V)
    (g₀ : Fin n → Prop) (q₀ : Fin n → Fin n)
    (e₀ : ↥(chosen r a₁.2) → Fin n) : Prop where
  window : WindowBounds n m rank d D t N opt
  rows : y.1.1.1.1.1.2 ≤ rank
  station : Stationed c b (ticket τ) D d H t N ρ old y
  resilient : Resilient n c H y
  stage : Stock.Stage R y c (Mark.color (layout τ) root
    {i | c.virtual i.val = true} (leafPrice n (c.strip y)))
    b (Bottom.names y) root (Bottom.refresh (c.strip y) Y)
    g₀ q₀ r a₁ e₀ opt H N d
  visible : Mark.Exposed (layout τ) root (Stock.scope R (others R g₀)) c
  pin : Bottom.readPin n y (Wedge.home R) = root
  keys : Names (layout τ) b

variable {rank : ℕ}

theorem Live.back
    (j : Live (a₁:=a₁) τ₁ y c b root Y₁ opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀) :
    Stock.Background n N d rank c y :=
  (j.window.launch j.station j.stage.image j.keys j.visible j.stage.request j.rows).2

theorem Reentry.Armed.live {s₀ : Reentry F}
    (u : Reentry.Armed (a₁:=a₁) s₀ τ₁ root Ω P opt rank H N R pieces) :
    Live (a₁:=a₁) τ₁ s₀.restored s₀.stock s₀.addr root s₀.file.table
      opt rank H N s₀.bound s₀.span s₀.elapsed (s₀.pins n) s₀.startData
      R (dummyRow τ₁) (mate τ₁) (Units τ₁) :=
  ⟨u.window,u.rows,u.station,u.resilient,u.stage,u.restaged.visible,
    u.restaged.pin,u.restaged.keys⟩

end

end Bound

end NR53.Branched.Rescan.Period

import NR53.InitLabPeriodRenewAdvance
import NR53.PortEnd
import NR53.InitLabPeriodMotionReal
import NR53.InitLabPeriodMotionFee

/-! Expose a partial clock, including odd residual times, before rearming the gates. -/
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
variable {rank t' j₀ : ℕ} {y' : Cabinet F}
  {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' V'}
  {pieces' : V' → FamilyOut F (Fin n)}
  {ℓ : Layout m S n}

def partialStart (z₀ : Depot F) (j : ℕ) : Cabinet F :=
  (((z₀.1.1,0,j,fun _ => j),0,fun _ _ => 0),z₀.2)

def halfway (z₀ : Depot F) (j : ℕ) : Cabinet F :=
  Front.conclude (partialStart z₀ j)

theorem Stationed.follow
    (v : Stationed c b α₀ D d H t N ρ₀ y₀ y)
    (j : Front.Walk R y pieces y') (pos : 0 < D) (age : t+leftTime y < D+2) :
    Stationed c b α₀ D d H (t+leftTime y) N ρ₀ y₀ y' := by
  obtain ⟨g,p⟩ := walk_sides j
  obtain ⟨lock,frames⟩ := v.clock.walk pos j age
  refine ⟨?_,?_,lock,v.order.walk j,j.sums v.sums,v.ids,v.prior.still frames,?_⟩
  · rw [g];exact v.labels
  · rw [g,p]
    exact v.partition.walk_arranged v.clock v.order pos j age
  rw [g]
  exact Sheltered.walk v.clearance v.clock pos j age

theorem Resilient.follow
    (v : Resilient n c H y)
    (k : Locked D t (c.levels n) ρ₀ y)
    (j : Front.Walk R y pieces y') (pos : 0 < D) (age : t+leftTime y < D+2) :
    Resilient n c H y' := by
  have frames := (k.walk pos j age).2
  intro i
  rw [(walk_sides j).1]
  exact Fenced_enough (Sheltered.walk v k pos j age i) (fun a _ _ _ l => frames a _ l)

/-! The ordinary recovery frame only needs the isolated axes to be flat. -/
set_option maxHeartbeats 620000 in
theorem OnBoard.partial_frame (a : OnBoard E root y) (q : Portals R y pieces g₀ q₀)
    (flat : ∀ i ∈ protectedAxes g₀ q₀, (y.2 i.val).1 = 0)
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
  have owners := Bottom.name_spec q.stack.root.data q.gates v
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
    ⟨E,f,v,enc⟩,?_,out,?still,fix,owners,Bottom.refresh_values q.stack sz sums⟩
  · intro i k e
    apply paired_even q.stack v a.good sz e
    have m : ∀ i, c.virtual i.val = c.virtual (root i).val := z.marks
    exact (m i).trans ((congrArg (fun l : Fin n => c.virtual l.val) e).trans (m k).symm)
  intro i _
  have r := a.pin i
  rw [pointed,q.stack.root.data.hub] at r
  exact r
  case still =>
    intro i h
    have g : g₀ (Wedge.home R i) := Classical.byContradiction fun e => h e
    exact (a.good i).head.mp (flat i (protected_of_home q.single _ g))

/-! Reissue a live search certificate while the isolated tips still have nonzero price. -/
set_option maxHeartbeats 950000 in
theorem Live.partial_restore
    (v : Live (a₁:=a₁) τ₁ y c b root Y₁ opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (q : Portals R' y' pieces' g₀ q₀) (tips : Function.Injective R'.tip)
    (flat : ∀ i ∈ protectedAxes g₀ q₀, (y'.2 i.val).1 = 0)
    (w : WindowBounds n m rank d D t' N opt)
    (st : Stationed c b (ticket τ₁) D d H t' N ρ₀ y₀ y')
    (re : Resilient n c H y')
    (board : OnBoard E root y') (enc : Flip.Encodes Y₁.1 E (Stock.columns n y))
    (row : y'.1.1.1.1.1.2 = y.1.1.1.1.1.2)
    (sides : Stock.columns n y' = Stock.columns n y)
    (paint : Front.paint n y'.1.1 = Front.paint n y.1.1) :
    Live (a₁:=a₁) τ₁ y' c b root Y₁ opt rank H N d D t' ρ₀ y₀ R' g₀ q₀ e₀ := by
  have old := v.stage.request
  have scope : Stock.scope R' (others R' g₀) = Stock.scope R (others R g₀) := by
    refine (released_scope q.head q.single).trans ?_
    exact (released_scope (R:=startHubs R y.1.1) old.display.head old.display.single).symm
  have vis : Mark.Exposed (layout τ₁) root (Stock.scope R' (others R' g₀)) c :=
    scope.symm ▸ v.visible
  have out : ∀ i ∉ Stock.scope R' (others R' g₀), c.virtual i.val ≠ true :=
    scope.symm ▸ v.stage.image.outside
  have req : Stock.Entrance (startHubs R' y'.1.1) y' g₀ q₀ r a₁ e₀ b.2.2 opt := by
    have z : (litData y'.1.1).1.2 = (litData y.1.1).1.2 := row
    exact ⟨q.graph,fun k => (((arranged_iff q.stack.root.data).mp st.order).exactSize k).small,
      tips,old.gates,old.cover,
      fun i => (old.sides i).trans_eq z.symm,old.saved,old.pos,z.symm ▸ old.cap⟩
  have rows : y'.1.1.1.1.1.2 ≤ rank := row.le.trans v.rows
  obtain ⟨shape,span₀,z⟩ := v.stage.image.casting
  rw [← paint] at z
  have trace := board.partial_frame (Y₁:=Y₁) q flat z v.keys out (sides.symm ▸ enc)
    v.stage.display.size st.sums
  exact ⟨w,rows,st,re,(w.launch st trace v.keys vis req rows).1,
    vis,(board.view q.stack.root.data).2,v.keys⟩

/-! The unrearmed endpoint keeps the same incidence tests for each isolated mate. -/
structure PartialMotion (z₀ : Depot F) (j₀ : ℕ) (root : Fin n → Fin n)
    {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} (R : Hubs D₀ V)
    (pieces : V → FamilyOut F (Fin n)) (g₀ : Fin n → Prop) (q₀ : Fin n → Fin n)
    {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} (R' : Hubs D' V')
    (pieces' : V' → FamilyOut F (Fin n)) : Prop where
  raw : Portals R' (halfway z₀ j₀) pieces' g₀ q₀
  rigid : Rigid R R' (protectedAxes g₀ q₀)
  fees : ∀ i, g₀ i → Front.fees R' pieces' (axis F i) = Front.fees R pieces (axis F i)
  singles : ∀ i, g₀ i → (halfway z₀ j₀).1.1.1.2 (q₀ i).val = z₀.1.1.2 (q₀ i).val - j₀
  carry : ∀ E f, Phys.View E root (piles n (Branched.start z₀ 0)) (Wedge.home R) D₀.B f →
    OnBoard E root (halfway z₀ j₀)

/-! Run any partial clock of length at most two before the period ends. -/
set_option maxHeartbeats 1900000 in
theorem Live.partial_advance [Fintype V]
    (v : Live (a₁:=a₁) τ₁ (Branched.start z₀ 0) c b root Y₁
      opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (a : Portals R (partialStart z₀ j₀) pieces g₀ q₀)
    (small : j₀ ≤ 2) (lt : t < D) :
    ∃ (U' V' : Type) (_ : Fintype U') (_ : Fintype V')
      (D' : Family F (Fin n) U') (R' : Hubs D' V')
      (pieces' : V' → FamilyOut F (Fin n)),
      PartialMotion z₀ j₀ root R pieces g₀ q₀ R' pieces' ∧
      Live (a₁:=a₁) τ₁ (halfway z₀ j₀) c b root Y₁
        opt rank H N d D (t+j₀) ρ₀ y₀ R' g₀ q₀ e₀ := by
  have w : Stacked R (Branched.start z₀ 0) pieces :=
    ⟨⟨a.stack.root.data,a.stack.root.pair,a.stack.root.base,a.stack.root.same⟩,
      a.stack.clean,a.stack.saved⟩
  have k : Function.Injective R.tip := v.stage.request.tips
  have flat := old_flat v.stage
  have pos : 0 < D := by omega
  have age : t+j₀ < D+2 := by omega
  have j := Front.walk a.stack
  obtain ⟨U',V',u',v',D',R',pieces',raw,inj,rigid,_,fee,_⟩ := j.portals a k
  obtain ⟨fixed,quote,_⟩ := j.fixed_gates a
  have f : ∀ i ∈ protectedAxes g₀ q₀, ((halfway z₀ j₀).2 i.val).1 = 0 :=
    fun i h => (congrArg Prod.fst (fixed i h (flat _ h))).trans (flat _ h)
  have motion : PartialMotion z₀ j₀ root R pieces g₀ q₀ R' pieces' := by
    refine ⟨raw,rigid,fee,?_,?_⟩
    · intro i h
      exact quote i h
    intro E f h
    have p : OnBoard E root (partialStart z₀ j₀) :=
      on_board w.root.data h v.stage.display.depth_valid v.pin
    have u := p.walk j
    exact ⟨u.visible,u.good,u.pin⟩
  refine ⟨U',V',u',v',D',R',pieces',motion,?_⟩
  obtain ⟨E,f₀,p,b₀⟩ := v.stage.image.matrix
  obtain ⟨co,pa⟩ := walk_sides j
  have st : Stationed c b (ticket τ₁) D d H t N ρ₀ y₀ (partialStart z₀ j₀) :=
    ⟨v.station.labels,v.station.partition,v.station.clock.copy rfl rfl,
      v.station.order,v.station.sums,v.station.ids,v.station.prior.still (fun _ _ _ => rfl),v.station.clearance⟩
  have res : Resilient n c H (partialStart z₀ j₀) := v.resilient
  exact v.partial_restore raw inj f {v.window with age := age}
    (Stationed.follow st j pos age) (res.follow st.clock j pos age)
    (motion.carry E f₀ p) b₀ (congrArg Prod.snd j.finished.2.2) co pa

/-! The price sum of a visible pair is unchanged during a partial clock. -/
theorem PartialMotion.real_sum [Fintype V]
    (_u : PartialMotion z₀ j₀ root R pieces g₀ q₀ R' pieces')
    (v : Live (a₁:=a₁) τ₁ (Branched.start z₀ 0) c b root Y₁
      opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (q : i ∈ Stock.scope R (others R g₀))
    (a : c.virtual i.val ≠ true) (p : root i ≠ i) :
    let y := Branched.start z₀ 0
    let y' := halfway z₀ j₀
    leafPrice n (c.strip y') (root i) + leafPrice n (c.strip y') i =
      leafPrice n (c.strip y) (root i) + leafPrice n (c.strip y) i := by
  obtain ⟨_,_,hc,h⟩ := v.two q a p
  obtain ⟨l,w⟩ := v.stage.image.branches
  have w₁ : Stacked R (partialStart z₀ j₀) l :=
    ⟨⟨w.root.data,w.root.pair,w.root.base,w.root.same⟩,w.clean,w.saved⟩
  obtain ⟨C,f,z,_⟩ := v.stage.image.matrix
  have seen : OnBoard C root (partialStart z₀ j₀) :=
    on_board w.root.data z v.stage.display.depth_valid v.pin
  have sum := seen.visible_sum (Front.walk w₁) h p
  have e := v.stage.display.size
  dsimp only
  rw [Stock.strip_leaf e hc,Stock.strip_leaf e a,Stock.strip_leaf e hc,Stock.strip_leaf e a]
  exact sum

/-! Hidden prices track the difference of the observed lengths at either endpoint of the partial clock. -/
theorem PartialMotion.cut_change [Fintype V]
    (_u : PartialMotion z₀ j₀ root R pieces g₀ q₀ R' pieces')
    (v : Live (a₁:=a₁) τ₁ (Branched.start z₀ 0) c b root Y₁
      opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (v' : Live (a₁:=a₁) τ₁ (halfway z₀ j₀) c b root Y₁
      opt rank H N d D (t+j₀) ρ₀ y₀ R' g₀ q₀ e₀)
    (lt : t < D) (h : c.virtual i.val = true) :
    let y := Branched.start z₀ 0
    let y' := halfway z₀ j₀
    leafPrice n (c.strip y') i = stretch (leafPrice n (c.strip y)) (root i)
      ((currentLengths n y' i.val:ℤ) - currentLengths n y i.val) i := by
  obtain ⟨l,w⟩ := v.stage.image.branches
  have w₁ : Stacked R (partialStart z₀ j₀) l :=
    ⟨⟨w.root.data,w.root.pair,w.root.base,w.root.same⟩,w.clean,w.saved⟩
  have k : Locked D t (c.levels n) ρ₀ (partialStart z₀ j₀) :=
    ⟨v.station.clock.depth,v.station.clock.time,v.station.clock.pin⟩
  have m : 0 < c.levels n i := Nat.zero_lt_one.trans_eq (cutoff v.station h).symm
  have time : t + leftTime (partialStart z₀ j₀) < D+2 :=
    v'.window.age
  have change₀ := locked_price k (by omega) (Front.walk w₁) time m
  have eq : leafPrice n (halfway z₀ j₀) i =
      leafPrice n (Branched.start z₀ 0) i :=
    change₀
  dsimp only
  rw [v'.cut_fee h,stretch,stretch,eq,v.cut_fee h,stretch]
  split <;> omega

end Bound

end NR53.Branched.Rescan.Period

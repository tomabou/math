import NR53.InitLabPeriodRenewWalk
import NR53.WideLabUpperLabels
import NR53.RecordPair
import NR53.InitLabPeriodMotionFixed

/-! A visible two-axis leaf in a mixed forest receives opposite residual shifts in a single primitive movement, even when the other leaves are virtual. -/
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
variable {rank : ℕ} {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' V'}
  {pieces' : V' → FamilyOut F (Fin n)}

section
open Phys.Recording

theorem two_shift {E₁ : Matrix (Fin n) (Fin n) F} {J₀ : R.Resolution} (g₁ : Guide J₀)
    (q : Phys.View E root u (Wedge.home R) E₁ v₁)
    (l : Loaded R s p u pieces) (y : ∀ i, TrueDepth (u i))
    (h : Refill.localName root j i) (a : j ≠ i) :
    Recording.shift g₁ j u t + Recording.shift g₁ i u t = 0 := by
  have e := q.covers _ _ (h.1.trans h.2.1.symm)
  have f := (home_iff R _ _).mp e
  have d := g₁.together f
  have z : g₁.toHead j = g₁.toHead i := Subtype.ext d
  have b : g₁.stage.level j = g₁.stage.level i := by
    rw [← g₁.stage.common j,d,g₁.stage.common]
  have m : newFrame g₁ j ↔ newFrame g₁ i := by unfold newFrame; rw [b,z]
  have v : (u j).1 = (u i).1 := ((l _).size _ f).trans ((l _).size _ rfl).symm
  simp only [Recording.shift,← v,← m]
  split
  next r =>
    have w : root (Wedge.home R j) = j := by
      cases q.here j with
      | leaf _ pair => exact ((pair j).mp rfl).symm.trans h.1
      | node _ _ _ pts =>
        exact ((pts.exists_at j rfl).ne' ((y j).head.mp r.1)).elim
    rw [steady_at g₁ r.2] at w
    rw [← mul_add,opposite g₁ d b (h.2.2 _ w) a,mul_zero]
  exact zero_add _

theorem OnBoard.hop (v : OnBoard E root y) (w : Look R y pieces) :
    OnBoard E root (hopBack y) := by
  obtain ⟨f,r⟩ := v.visible
  rw [(printed w.state.root.data).1,(printed w.state.root.data).2] at r
  refine ⟨?_,StepView.next_depth w v.good,fun i =>
    (hop_pointer w i (v.good _) (Nat.zero_le _) (Nat.zero_le _)).symm.trans (v.pin i)⟩
  rw [(printed w.next.root.data).1,(printed w.next.root.data).2]
  exact StepView.fresh w r

theorem OnBoard.visible_sum (v : OnBoard E root y) (u : Front.Walk R y pieces y₀)
    (h : Refill.localName root j i) (a : j ≠ i) :
    leafPrice n y₀ j + leafPrice n y₀ i = leafPrice n y j + leafPrice n y i := by
  induction u with
  | stop => rfl
  | step w _ ih =>
    obtain ⟨⟨f,z⟩,_⟩ := v.view w.state.root.data
    rw [ih (v.hop w),StepView.quote w,StepView.quote w,add_add_add_comm,
      two_shift w.guide z w.state.saved v.good h a,add_zero]

end

/-! The two visible legs keep exactly their total price after the entire walk and the final resetting of the temporary tips. -/
theorem Live.two
    (v : Live (a₁:=a₁) τ₁ y c b root Y₁ opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (q : i ∈ Stock.scope R (others R g₀))
    (a : c.virtual i.val ≠ true) (p : root i ≠ i) :
    ¬g₀ i ∧ ¬g₀ (root i) ∧ c.virtual (root i).val ≠ true ∧
      Refill.localName root (root i) i := by
  obtain ⟨k,h⟩ := v.visible i q a
  obtain ⟨α,l,r⟩ := v.stage.image.casting
  have hi := (r.pair (root i) k (Mark.color_spec.mpr h) i rfl (Ne.symm p)).1
  have no (j : Fin n) (m : Wedge.home R j = Wedge.home R i) : ¬g₀ j := by
    intro u
    have e : Wedge.home R j = j := v.stage.request.display.head _ u
    exact q (show g₀ (Wedge.home R i) by rwa [← m,e])
  obtain ⟨C,f,w,_⟩ := v.stage.image.matrix
  exact ⟨no i rfl,no _ (w.covers _ _ (v.stage.image.fixed i)),
    fun y => a ((r.marks i).trans y),hi⟩

theorem Motion.real_sum [Fintype V]
    (u : Motion z₀ root R pieces g₀ q₀ R' pieces')
    (v : Live (a₁:=a₁) τ₁ (Branched.start z₀ 0) c b root Y₁
      opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (q : i ∈ Stock.scope R (others R g₀))
    (a : c.virtual i.val ≠ true) (p : root i ≠ i) :
    let y := Branched.start z₀ 0
    let y' := Branched.start (moved z₀ 1) 0
    leafPrice n (c.strip y') (root i) + leafPrice n (c.strip y') i =
      leafPrice n (c.strip y) (root i) + leafPrice n (c.strip y) i := by
  obtain ⟨ha,hb,hc,h⟩ := v.two q a p
  obtain ⟨l,w⟩ := v.stage.image.branches
  have w₁ : Stacked R (Branched.start z₀ 1) l :=
    ⟨⟨w.root.data,w.root.pair,w.root.base,w.root.same⟩,w.clean,w.saved⟩
  obtain ⟨C,f,z,_⟩ := v.stage.image.matrix
  have seen : OnBoard C root (Branched.start z₀ 1) :=
    on_board w.root.data z v.stage.display.depth_valid v.pin
  have sum := seen.visible_sum (Front.walk w₁) h p
  have e := v.stage.display.size
  dsimp only
  rw [Stock.strip_leaf e hc,Stock.strip_leaf e a,Stock.strip_leaf e hc,Stock.strip_leaf e a,
    moved,closed_price u.raw hb,closed_price u.raw ha]
  exact sum

end Bound

end NR53.Branched.Rescan.Period

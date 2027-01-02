import NR53.InitLabPeriodRenewMirror
import NR53.InitLabPeriodResilientStart

/-! One actual numerical unit advances the period clock by two and returns both the new search certificate and the retained physical data at that very endpoint. -/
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

theorem port_price
    (a : Portals R y pieces g₀ q₀)
    (i : Fin n) (s : g₀ i) :
    zeroTips y (q₀ i).val = y.1.1.1.2 (q₀ i).val := by
  have z : ¬g₀ (q₀ i) := by
    intro v
    have k := a.head _ v
    have r := (a.single _ s).mate
    rw [r.1] at k
    exact r.2 k.symm
  rw [zeroTips,a.stack.root.data.length,tab_in _ _ (q₀ i).isLt,
    a.stack.root.data.input,a.gates.offGate _ z,ite_eq_left rfl]

set_option maxHeartbeats 1900000 in
theorem Live.advance [Fintype V]
    (v : Live (a₁:=a₁) τ₁ (Branched.start z₀ 0) c b root Y₁
      opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (a : Portals R (Branched.start z₀ 1) pieces g₀ q₀)
    (lt : t < D) :
    ∃ (U' V' : Type) (_ : Fintype U') (_ : Fintype V')
      (D' : Family F (Fin n) U') (R' : Hubs D' V')
      (pieces' : V' → FamilyOut F (Fin n)),
      Motion z₀ root R pieces g₀ q₀ R' pieces' ∧
      Live (a₁:=a₁) τ₁ (Branched.start (moved z₀ 1) 0) c b root Y₁
        opt rank H N d D (t+2) ρ₀ y₀ R' g₀ q₀ e₀ := by
  have w : Stacked R (Branched.start z₀ 0) pieces :=
    ⟨⟨a.stack.root.data,a.stack.root.pair,a.stack.root.base,a.stack.root.same⟩,
      a.stack.clean,a.stack.saved⟩
  have k : Function.Injective R.tip := v.stage.request.tips
  have flat := old_flat v.stage
  have pos : 0 < D := by omega
  have age : t+2*1 < D+2 := by omega
  have j := Front.walk a.stack
  obtain ⟨U',V',u',v',D',R',pieces',raw,inj,rigid,mr,fee,_⟩ := j.portals a k
  obtain ⟨fixed,quote,clock⟩ := j.fixed_gates a
  have f : ∀ i ∈ protectedAxes g₀ q₀, ((run z₀ 1).2 i.val).1 = 0 :=
    fun i h => (congrArg Prod.fst (fixed i h (flat _ h))).trans (flat _ h)
  have ts : (run z₀ 1).1.1.2.1 = -2*(1:ℤ) := by
    rw [run,clock]
    change (0:ℤ) - (↑(2*1:ℕ):ℤ) = _
    omega
  have clear := cleared (stepCount:=1) raw inj f ts z₀.1.2
  have motion : Motion z₀ root R pieces g₀ q₀ R' pieces' := by
    refine ⟨raw,clear,rigid,mr.trans (reset_mirror _ _ _ _ _),fee,?_,?_⟩
    · intro i h
      rw [moved,close]
      change zeroTips (run z₀ 1) (q₀ i).val = _
      rw [run,port_price raw _ h]
      exact (quote i h).trans (by simp [evalAt,leftTime,Branched.start,Ordinary.preset])
    intro E f h
    have p : OnBoard E root (Branched.start z₀ 1) :=
      on_board w.root.data h v.stage.display.depth_valid v.pin
    have u := p.walk j
    exact ⟨u.visible,u.good,u.pin⟩
  refine ⟨U',V',u',v',D',R',pieces',motion,?_⟩
  obtain ⟨E,f₀,p,b₀⟩ := v.stage.image.matrix
  obtain ⟨co,pa⟩ := walk_sides j
  exact v.restore clear (v.window.step lt) (v.station.advance w a k flat pos age)
    (v.resilient.move v.station w a.stack pos age)
    (motion.carry E f₀ p) b₀ (congrArg Prod.snd j.finished.2.2) co pa

end Bound

end NR53.Branched.Rescan.Period

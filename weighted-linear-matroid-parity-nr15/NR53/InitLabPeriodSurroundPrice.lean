import NR53.InitLabPeriodSurround
import NR53.TieLabObserveEntry
import NR53.PrefixRefill

/-! Every active file stack has the certified depth. An unselected exterior gate has its initial empty stack. -/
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
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
namespace Bound
namespace Launchpad
variable (w : Launchpad x τ b real root mask v X) (q : Face x root X E p P B)
    (a₀ : Surround y x X f p)
    (t₀ : Tops x E root (origins x n) p x.count X.full B P f G)

section

include w q a₀ t₀

omit a₀ in
theorem regular (i : Fin n) : TrueDepth (x.pile n x.count i) := by
  by_cases e : i ∈ X.zone
  · exact (t₀.past e).1
  rw [unstored q.tape.kept w.count e]
  exact ⟨Iff.rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

omit q a₀ t₀ in
theorem off_mask (e : i ∉ X.zone) : mask i.val ≠ true :=
  fun g => e (X.hidden_subset ((w.marks _).mp g))

omit a₀ t₀ in
theorem outside_empty (e : i ∉ X.zone) : shows x n mask len i = blankPile F := by
  rw [shows,adjusted,anchor,ite_eq_right (w.off_mask e),unstored q.tape.kept w.count e]

theorem arranged (h : Marking x n mask len) (d D t : ℕ) :
    Arranged n (deck n m d D t x (raw n x real) b v mask) (deposited n x mask len y) := by
  intro i

  change Tier (floorAt n mask) (Hubs.side (small n y.1.1.1.1.1.2))
    (piles n (deposited n x mask len y))
    {j | currentPin n y j = currentPin n y i} (currentPin n y i)
  rw [deposited_piles w.size,a₀.rows,Restitch.paint_eq]
  by_cases u : i ∈ X.zone
  · rw [a₀.part t₀.split u,a₀.keys _ u]
    have e := t₀.split.inside _ u
    exact anchor_tier ((w.status q).part t₀ e).tier (h.bottom t₀ e)
  refine .flat (a₀.idempotent _ u) (fun _ => a₀.binary _ u) ?_
  intro j b
  rw [w.outside_empty q (a₀.off t₀.split u b)]
  rfl

omit a₀ in
theorem window (v₀ : Distance n D t x mask len) (i : Fin n) :
    Window (4*D+t) (rawMark mask (marksAt n D t mask x) i.val) (x.pile n x.count i) := by
  unfold rawMark
  rw [picked w.size]
  exact window_when (i:=i) (w.regular q t₀ i) (v₀.upper i)

end

/-! Apply one matching rule to each active component. The only additional terminals are the external two-axis groups. -/
section

include w q a₀ t₀

theorem shelter (a : Distance n D t x mask len) {σ : Fin n → Set (Fin n) → Prop}
    (active : Matching x mask (marksAt n D t mask x) X.zone σ)
    (gate : ∀ j K, TwoAxes K → (∀ i ∈ K, mask i.val ≠ true) → σ j K) :
    Sheltered (fun i : Fin n => marksAt n D t mask x i.val) σ (deposited n x mask len y) := by
  intro i
  change Fenced (fun i : Fin n => marksAt n D t mask x i.val) σ
    (piles n (deposited n x mask len y)) {j | currentPin n y j = currentPin n y i}
      (currentPin n y i)
  rw [deposited_piles w.size]
  by_cases u : i ∈ X.zone
  · rw [a₀.part t₀.split u,a₀.keys _ u]
    have y := w.coded q i u
    rw [(t₀.live u).pin,component_eq t₀.split u] at y
    exact y.fenced (fun i _ => w.window q t₀ a i)
      (fun _ _ h => marked_one w.size h)
      (active.sub (t₀.split.closed (t₀.split.inside _ u))) len

  refine .stop ?_ (gate _ _ (a₀.binary _ u)
    (fun _ h => w.off_mask (a₀.off t₀.split u h)))
  intro j h
  have o := a₀.off t₀.split u h
  rw [shows,adjusted,anchor,ite_eq_right (w.off_mask o)]
  exact (marked_real w.size (w.off_mask o)).antisymm (by
    rw [unstored q.tape.kept w.count o]
    exact Nat.zero_le _)

end

/-! Use the unmodified active stacks as the reference for the next extraction cost. -/
section

include w q a₀ t₀

omit q a₀ t₀ in
theorem prior (s : x.count ≤ 120*N) (len : Mem ℕ) (d D t : ℕ) (y : Cabinet F) :
    Prior n N (deck n m d D t x (raw n x real) b v mask)
      (Repair.Actual.localInput x 0 0 0) (deposited n x mask len y) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← w.size]
    exact (Repair.Actual.Observed.local_mass x 0 0 0).trans s
  · intro i
    have u := (Front.Archive.file_towers x i.val).2
    exact (u.trans s).trans (by nlinarith)
  · intro i f
    exact (marked_one (D:=D) (t:=t) w.size (mask:=mask) (i:=i) f).le
  · intro i f
    change marksAt n D t mask x i.val ≤ (x.towers i.val).2.1
    have r := i.isLt.trans_eq w.size.symm
    rw [File.towers,tab_in _ _ r,File.line,tab_in _ _ r]
    exact marked_real w.size (mask:=mask) (i:=i) f
  intro i f k _
  change mask i.val ≠ true at f
  change (x.towers i.val).2.2 k = (renewPiles n x mask len i.val).2.2 k
  rw [renewPiles,tab_in _ _ i.isLt,anchor,ite_eq_right f]

omit q a₀ t₀ in
theorem sums (i : Fin n) :
    Pile.Sums i.val (piles n (deposited n x mask len y) i) := by
  rw [deposited_piles w.size]
  exact anchor_sums (sums_write x i.val x.count)

omit a₀ in
theorem clock (h : Marking x n mask len) (s : Distance n D t x mask len) (y : Cabinet F) :
    let z := deposited n x mask len y
    let l := fun i : Fin n => marksAt n D t mask x i.val
    Locked D t l (fun i => pointed z i.val (l i)) z := by
  have e (i : Fin n) : (deposited n x mask len y).2 i.val = shows x n mask len i :=
    congrFun (deposited_piles w.size) i
  refine ⟨?_,?_,fun _ => rfl⟩
  · intro i
    rw [e]
    exact anchor_depth (i:=i) (w.regular q t₀ i) (h.positive _)
  intro i
  rw [e,picked w.size]
  exact clock_at (w.regular q t₀ i) _ (s.upper i) (s.lower i)

end

end Launchpad
end Bound

end NR53.Branched.Rescan.Period

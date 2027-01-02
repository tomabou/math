import NR15.Root.MdPopPath
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo.Pop
open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR15.Flag.Lookahead NR15.Flag.Tail NR15.Run
open NR15.Stairs NR15.Tenure NR15.Payments
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p r ℓ B i k j f t D C : ℕ} [NeZero n]
  {h : Pitch} {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r ℓ} {S S₀ : Selection r}
  {task : Reprice.Task (Ordinary.Name p S₀) n}
  {X J Y Z : Selection p} {x z : Mem Bool} {clocks : Mem ℕ}
  {y : Bunch F} {m : NR15.Chart.Marks F} {b : ℤ} {δ : ℝ}
  {solver : NR53.Recovery.Book.Solver F}
set_option maxRecDepth 5000
set_option maxHeartbeats 2800000
set_option quotPrecheck false
local notation "plan₁" => beginAt h n p r y x z j f t
local notation "st₁" => (plan₁).trail solver
local notation "end₁" => (plan₁).extent solver
local notation "choose₁" => (plan₁).selection solver
local notation "dist₁" => (plan₁).total solver
local notation "init₁" => oldMark p x
local notation "exit₁" => (plan₁).exit solver

theorem Progress.advance {s : March F} {l : ℕ}
    (v : Progress s δ solver C B i)
    (fee : Ready (s.order solver i) δ solver C
      (price δ s.scale i (s.due solver i) B (toll s.scale i (s.total solver i)) l))
    (st : Stable (s.selection solver 0) (s.selection solver i) (s.selection solver (i+1)))
    (upper : l ≤ 2*distance (s.selection solver i) (s.selection solver (i+1)) + 2*groups s.scale)
    (len : l ≤ 2*s.scale.rows)
    (lower : 2*distance (s.selection solver i) (s.selection solver (i+1)) ≤ l) :
    Progress s δ solver C B (i+1) := by
  refine ⟨v.1.step fee (toll_step s.scale st upper i),?_⟩
  have u := v.2
  unfold March.total at u ⊢
  rw [st.measured,Nat.succ_mul i]
  omega

theorem Steps.opened
    (v : Steps (n:=n) h i clocks S₀ A w L S y m b x z j f t δ solver C B)
    (permit : Permit h n p r B clocks y)
    (dt : 0 < δ) (δ₁ : δ ≤ 1) (ok : NR53.Recovery.Book.Double.Solves δ solver C)
    (le : i ≤ h.d) :
    Progress (plan₁) δ solver C B (i+1) ∧
    ∃ l, Delivered (n:=n) h i clocks S₀ A w L (init₁) ((choose₁) i) ((choose₁) (i+1)) S m b
      (toll h (i+1) ((dist₁) (i+1))) (full h (i+1) ((dist₁) (i+1))) l ((st₁) (i+1)).1 := by
  let s := plan₁
  obtain ⟨a₀,a₁⟩ := v
  have age : i ≤ s.scale.d+1 := Nat.le_succ_of_le le
  have cap := permit.safe (s.trail solver i).1.2.2 i (s.bill solver i) le (s.flow solver i age)
  obtain ⟨l,len,up,fee,del⟩ := a₁.step (permit.size i le) le permit.fresh cap dt δ₁ ok
    (start₀:=x) (now₀:=s.mark solver i) rfl rfl
  have u := del.stable
  have z₀ := (permit.size i le).valid
  exact ⟨a₀.advance fee u.1 up len u.2,l,
    del.more (toll_step h u.1 up i) (full_step z₀ u.1 up i)⟩

end NR15.Root.Cargo.Pop

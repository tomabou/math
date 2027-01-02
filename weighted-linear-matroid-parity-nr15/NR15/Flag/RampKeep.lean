import NR15.Flag.Ramp
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}

variable {T₁ T₂ : ℕ → Station.Node F N} {D₁ D₂ : ℕ → Stroke F N}
    {T T' T'' : Tape F} {X : Mix.Shelf}


/-- Compatibility of two partial executions up to a cut. -/
structure Preserve (n : ℕ) (T₀ T₁ : ℕ → Station.Node F N) (D₀ D₁ : ℕ → Stroke F N)
    (T T' : Tape F) : Prop where
  stage : ∀ i ≤ n, T₀ i = T₁ i
  effect : ∀ i < n, D₀ i = D₁ i
  event : ∀ i < n, T.1 i = T'.1 i
  page : ∀ i < n, T.2 i = T'.2 i

namespace Preserve
variable (c : Preserve n T₀ T₁ D₀ D₁ T T')

theorem same : Preserve n T₀ T₀ D₀ D₀ T T :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

include c
theorem restrict (w : o ≤ n) : Preserve o T₀ T₁ D₀ D₁ T T' :=
  ⟨fun _ p => c.stage _ (p.trans w),fun _ p => c.effect _ (p.trans_le w),
    fun _ p => c.event _ (p.trans_le w),fun _ p => c.page _ (p.trans_le w)⟩

theorem trans (u : Preserve t T₁ T₂ D₁ D₂ T' T'') (w : n ≤ t) :
    Preserve n T₀ T₂ D₀ D₂ T T'' :=
  ⟨fun _ p => (c.stage _ p).trans (u.stage _ (p.trans w)),
    fun _ p => (c.effect _ p).trans (u.effect _ (p.trans_le w)),
    fun _ p => (c.event _ p).trans (u.event _ (p.trans_le w)),
    fun _ p => (c.page _ p).trans (u.page _ (p.trans_le w))⟩

theorem shelf (v : Mix.Same X (Mix.Pack.shelf (n,Station.Node.list ∘ T₀))) :
    Mix.Same X (Mix.Pack.shelf (n,Station.Node.list ∘ T₁)) := by
  refine ⟨v.orderly,?_⟩
  intro d i
  rw [v.equal,Mix.Pack.name,Mix.Pack.name,Weave.mem_saved,Weave.mem_saved]
  constructor <;> rintro ⟨j,r,h⟩
  · exact ⟨j,r,by simpa only [Function.comp_apply,← c.stage j r] using h⟩
  exact ⟨j,r,by simpa only [Function.comp_apply,c.stage j r] using h⟩
end Preserve

def append (T : Tape F) (n : ℕ) (e : Sluice.Entry F) (V : Page F) : Tape F :=
  (store T.1 n e,store T.2 n V)

local notation "next₁" => (store T₀ (n+1) C)
local notation "effect₁" => (store D₀ n D)
local notation "tape₁" => (append T n (Stroke.entry D) V)

theorem keep : Preserve n T₀ next₁ D₀ effect₁ T tape₁ :=
  ⟨fun j h => (store_other _ _ (Nat.lt_succ_of_le h).ne).symm,
    fun j h => (store_other _ _ h.ne).symm,fun j h => (store_other _ _ h.ne).symm,
    fun j h => (store_other _ _ h.ne).symm⟩

variable (v : Course p q K J l n s uid T₀ D₀ T.2)
    (u : Link p q K J l n s uid (T₀ n) D V C)
    (j₁ : 0 < n → Joined (T₀ n) (D₀ (n-1)) D)
    (b₁ : n < Ridge.finish p q)
include v u j₁ b₁ in
theorem Course.next :
    Course p q K J l (n+1) s uid next₁ effect₁ tape₁.2 := by
  have r : Preserve n T₀ next₁ D₀ effect₁ T tape₁ := keep
  refine ⟨by rw [← r.stage _ (Nat.zero_le _)]; exact v.start,
    by rw [← r.stage _ (Nat.zero_le _)];exact v.live,b₁,
    by rw [← r.stage _ (Nat.zero_le _)];exact v.cost,?_,?_⟩
  · intro i h
    rcases (Nat.lt_succ_iff.mp h).lt_or_eq with g|g
    · rw [← r.stage _ g.le,← r.stage _ g,← r.effect _ g,← r.page _ g]
      exact v.each i g
    subst i
    simpa only [append,store_same,← r.stage n le_rfl] using u
  intro i h a
  rw [← r.stage _ (Nat.le_of_lt_succ h),← r.effect (i-1) (by omega)]
  rcases (Nat.lt_succ_iff.mp h).lt_or_eq with g|rfl
  · rw [← r.effect _ g]
    exact v.last i g a
  rw [store_same]
  exact j₁ a
end NR15.Flag.Aux.Ramp

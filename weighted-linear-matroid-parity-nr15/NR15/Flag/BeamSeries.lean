import NR15.Flag.BeamPost
/-! A sequence on nested row sets yields a simultaneous trace
on its terminal row set. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Beam
open NR53 NR53.Wedge Module NR15.Run NR15.Flag.Ordered
open NR15.Flag.Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {s : Fin N → ℤ} {i j k : Fin N} {u v : ℤ} {T : Set (Fin N)}
    {A B : Fin N → F} {c : Bool}
    {uid : Fin N → ℕ} {row : Ids}
    {φ : Dual F (Fin N → F)}

variable {n t k₀ m o : ℕ} {D : Mem (Sluice.Entry F)}
    {X Y Z : ℕ → Surface F N} {J : ℕ → Fin N}


structure Series (s : Fin N → ℤ) (uid : Fin N → ℕ) (n : ℕ) (D : Mem (Sluice.Entry F))
    (X Y : ℕ → Surface F N) (J : ℕ → Fin N) : Prop where
  nested : ∀ t < n, (X t).Agrees (Y t)
  colored : ∀ t ≤ n, Colored s (X t)
  added : ∀ t < n, Colored s (Y t)
  phase : ∀ t < n, Phase uid (Y t) (X (t+1)) (D t) (J t)

def fill (Y : ℕ → Surface F N) (Z : Surface F N) (n t : ℕ) :=
  scan Z (fun i z => backfill (Y (n-(i+1))) z) (n-t)

theorem fill_end : fill Y (X n) n n = X n := by rw [fill,Nat.sub_self];rfl

theorem fill_step (u : t < n) : fill Y (X n) n t = backfill (Y t) (fill Y (X n) n (t+1)) := by
  unfold fill
  rw [show n-t=n-(t+1)+1 by omega]
  simp only [scan,show n-(n-(t+1)+1)=t by omega]

structure Full (s : Fin N → ℤ) (uid : Fin N → ℕ) (n : ℕ) (D : Mem (Sluice.Entry F))
    (Z : ℕ → Surface F N) (J : ℕ → Fin N) : Prop where
  same : ∀ t ≤ n, (Z t).dom = (Z n).dom
  colored : ∀ t ≤ n, Colored s (Z t)
  phase : ∀ t < n, Phase uid (Z t) (Z (t+1)) (D t) (J t)

namespace Series
variable (b : Series s uid n D X Y J)
local notation "complete₀" => (fill Y (X n) n)
include b

theorem growth (u : t ≤ m) (v : m ≤ n) : (X t).dom ⊆ (X m).dom := by
  induction m, u using Nat.le_induction with
  | base => exact Set.Subset.refl _
  | succ m _ ih =>
    rw [← (b.phase _ v).dom]
    exact (ih (by omega)).trans (b.nested _ v).1

theorem final_size (u : t ≤ n) : (complete₀ t).dom = (X n).dom := by
  induction t using WellFounded.induction (measure (fun t => n-t)).wf with
  | h t ih =>
    rcases u.eq_or_lt with rfl|h
    · rw [fill_end]
    rw [fill_step h]
    exact ih (t+1) (by change n-(t+1)<n-t;omega) h

theorem source (u : t < n) : (Y t).Agrees (complete₀ t) := by
  rw [fill_step u]
  apply Surface.backfilled
  rw [b.final_size u,(b.phase t u).dom]
  exact b.growth u le_rfl

theorem destination (u : t ≤ n) : (X t).Agrees (complete₀ t) := by
  rcases u.eq_or_lt with rfl|h
  · rw [fill_end]; exact .refl _
  exact (b.nested _ h).trans (b.source h)

theorem dye (u : t ≤ n) : Colored s (complete₀ t) := by
  induction t using WellFounded.induction (measure (fun t => n-t)).wf with
  | h t ih =>
    rcases u.eq_or_lt with rfl|h
    · rw [fill_end]; exact b.colored _ le_rfl
    rw [fill_step h]
    exact (b.added _ h).backfill (ih (t+1) (by change n-(t+1)<n-t;omega) h)

theorem full : Full s uid n D complete₀ J := by
  refine ⟨fun t h => (b.final_size h).trans (b.final_size le_rfl).symm,fun _ => b.dye,?_⟩
  intro t h
  rw [fill_step h]
  exact (b.phase t h).fill (b.destination h)

end Series
end NR15.Flag.Aux.Beam


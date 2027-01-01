import FastLDMI.Replay.Low

/-! # Installing a priced row and a snapshot -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Replay
open Polar Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {s : Event V K}
  {L M N A : Matrix V V K} {x y z : Stripe V K} {i j : V} {q : V → ℤ}

structure Action (V K : Type) where
  hub : V
  row : V → K

def pay (s : Event V K) (g : Action V K) (q : V → ℤ) (i : V) :=
  if i ∈ s.scope then grow q g.hub s.len i else q i

def install (s : Event V K) (g : Action V K) (y : Stripe V K)
    (A : Matrix V V K) : Stripe V K :=
  ⟨fun i => if i ∈ s.scope then g.hub else y.m i,
    pay s g y.q,fun i => if i = g.hub then
      Twig.fork s.len g.row (snapshot y A).toBed y.nodes else y.nodes i⟩

structure Correct (P : Input V K) (D : Finset V) (s : Event V K) (g : Action V K)
    (L N : Matrix V V K) (q : V → ℤ) : Prop where
  hub : g.hub ∈ s.scope
  row : ∀ i, g.row i ≠ 0 → i ∈ s.scope
  read : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span (fun i => i ∈ s.scope) e → ∀ i j, e i = s.hub → e j = g.hub →
      Reads P D e L N i j q g.row

variable {g : Action V K}

theorem Correct.renewal (a : Correct P D s g L N y.q) :
    Renewal P (fun i => i ∈ s.scope) D s.hub g.hub s.len L N (fan g.hub g.row * N)
      y.q (install s g y A).q g.row := by
  refine ⟨a.hub,a.read,fun i v => if_pos v,fan_retouch a.hub a.row _⟩

namespace Match
variable (u : Match P Q D x y L N) (t : Step P D x L s z M)
  (a : Correct P D s g M N y.q)
include u t

theorem scope_iff (i : V) : y.m i ∈ s.scope ↔ i ∈ s.scope :=
  t.closed (u.project i)

include a

theorem changed (A : Matrix V V K) (i : V) :
    (install s g y A).m ((install s g y A).m i) = (install s g y A).m i := by
  by_cases h : i ∈ s.scope
  · simp only [install,if_pos h,if_pos a.hub]
  simp only [install,if_neg h,if_neg (mt (u.scope_iff t i).mp h),u.fixed]

theorem equivalent (A : Matrix V V K) (i j : V) :
    (install s g y A).m i = (install s g y A).m j ↔ z.m i = z.m j := by
  have n (i) (h : i ∉ s.scope) : y.m i ≠ g.hub :=
    fun w => h ((u.scope_iff t _).mp (w.symm ▸ a.hub))
  dsimp only [install]
  by_cases p : i ∈ s.scope
  · rw [if_pos p,(t.scope _).mp p]
    by_cases r : j ∈ s.scope
    · simp [r,(t.scope _).mp r]
    simp [r,Ne.symm (n j r),Ne.symm (mt (t.scope _).mpr r)]
  rw [if_neg p]
  by_cases r : j ∈ s.scope
  · simp [r,(t.scope _).mp r,n i p,mt (t.scope _).mpr p]
  rw [if_neg r,u.same,t.outside p,t.outside r]

theorem block_after : LocalTo z.m (fan g.hub g.row * N) := by
  apply LocalTo.mul _ (show LocalTo z.m N from fun _ _ v => t.finer (u.block v))
  intro i j v
  by_cases p : i = g.hub
  · subst i
    rw [fan,updateRow_self] at v
    rw [(t.scope _).mp a.hub,(t.scope _).mp (a.row _ v)]
  by_cases r : i = j
  · rw [r]
  exact (v (by rw [fan,updateRow_ne p,one_apply,if_neg r])).elim

theorem kept (A : Matrix V V K) (v : i ∉ s.scope) :
    (install s g y A).nodes ((install s g y A).m i) = y.nodes (y.m i) := by
  have z : y.m i ≠ g.hub := fun e => v ((u.scope_iff t i).mp (e.symm ▸ a.hub))
  simp only [install,if_neg v,if_neg z]

omit u in
theorem outer (A : Matrix V V K) (v : i ∉ s.scope) :
    Agrees (group x i) y.q (install s g y A).q N (fan g.hub g.row * N) := by
  have h : ∀ j, group x i j → j ∉ s.scope := fun _ w => mt (t.closed w).mp v
  refine ⟨fun j w => if_neg (h _ w),fun j k w _ => ?_⟩
  rw [other_row (show j ≠ g.hub from fun e => h _ w (e.symm ▸ a.hub))]

end Match
end
end FastLDMI.Replay

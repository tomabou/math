import Rank2.OnlineLocal.Dispatch

/-! Minimum work for all continuations. Useful when the first
part of a loop pays for bookkeeping or for a recursive call. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A B C : Wire} {α β : Type} {p : Flow A B α} {q : Flow B C β} {u v w : ℕ}

def Must (p : Flow A B α) (u : ℕ) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (h : K → ℕ) (x : A K)
    (D W : Wire) (e : W K) (k : α → Code (Both W B) D),
    u ≤ ((p.compile k).run h (e,x)).work

namespace Must

theorem pays (hp : Must p u) : EF'.Pays p u := by
  intro K _ _ h x
  have ht := hp K h x B A x (fun _ => .snd)
  simpa only [Flow.finish,Code.run,Run.bind,Run.pure,Nat.zero_add] using ht

theorem zero (p : Flow A B α) : Must p 0 := by unfold Must; intros;exact Nat.zero_le _

theorem weaken (hp : Must p u) (hu : v ≤ u) : Must p v :=
  fun K _ _ h x D W e k => hu.trans (hp K h x D W e k)

theorem bind (hp : Must p u) (f : α → Flow B C β) : Must (p.bind f) u := by
  intro K _ _ h x D W e k
  exact hp K h x D W e (fun i => (f i).compile k)

theorem map (hp : Must p u) (f : α → β) : Must (p.map f) u :=
  hp.bind fun i => Flow.ret (f i)

theorem test {t : Code A Flag} {r : Flow A B α} (hp : Must p u) (hr : Must r u) :
    Must (Flow.test t p r) (u+1) := by
  intro K _ _ h x D W e k
  have ht := hp K h x D W e k
  have hs := hr K h x D W e k
  simp only [Flow.test,Code.run,Run.bind,Run.pure,Run.step]
  change u+1 ≤ 0+(t.run h x).work + (1+(if (t.run h x).val then
    (p.compile k).run h (e,x) else (r.compile k).run h (e,x)).work)
  split <;> omega

theorem start {t : Code A Flag} (p r : Flow A B α) : Must (Flow.test t p r) 1 :=
  (zero p).test (zero r)

theorem exec {r : Code A B} (hr : EC.Pays r u) (i : α) : Must (Flow.exec r i) u := by
  intro K _ _ h x D W e k
  rw [Trace.exec _ i h x e k]
  exact (hr K h x).trans (Nat.le_add_right ..)

theorem lookup (p : Code A Index) (d b : ℕ) : Must (Peel.Dispatch.lookup p d b) d := by
  induction d generalizing b with
  | zero => exact zero _
  | succ d ih => rw [Peel.Dispatch.lookup]; exact (ih _).test (ih _)

end Must

end Rank2.Online

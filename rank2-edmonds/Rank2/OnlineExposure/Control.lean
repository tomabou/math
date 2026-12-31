import Rank2.Auto.Choice
import Rank2.OnlineExposure.Route
import Rank2.OnlineLocal.Guard

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


abbrev speed := 8388608
abbrev reserve := 65536

structure Cmd (A B : Wire) where
  ref : Guard (Code A B)
  run : EC ref.spec speed reserve

namespace Cmd

noncomputable def code (q : Cmd A B) := q.ref.spec

@[macro_inline] def attach {p : Code A B} (e : EC p c a)
    (hc : c ≤ speed := by decide) (ha : a ≤ reserve := by decide) : Cmd A B :=
  ⟨Guard.wrap p,(e.mono hc ha).adjust (Guard.spec_wrap _).symm⟩

@[simp] theorem code_attach {p : Code A B} (e : EC p c a)
    (hc : c ≤ speed) (ha : a ≤ reserve) : (attach e hc ha).code = p :=
  Guard.spec_wrap _

@[macro_inline] def branch {p : Code A Flag} (e : EC p c a)
    (l r : Unit → Cmd A B) (hc : c ≤ speed := by decide) (ha : a ≤ reserve := by decide) :
    Cmd A B :=
  attach ((e.mono hc ha).cond (fun _ => (l ()).run) (fun _ => (r ()).run))

@[simp] theorem code_branch {p : Code A Flag} (e : EC p c a)
    (l r : Unit → Cmd A B) (hc : c ≤ speed) (ha : a ≤ reserve) :
    (branch e l r hc ha).code = .cond p (l ()).code (r ()).code :=
  Guard.spec_wrap _

theorem pay {t v : ℕ} (ht : Credit N speed reserve w u)
    (hi : t+128 ≤ n*rate (N+w)) (hv : Credit (N+w) speed reserve j v)
    :
    Credit N speed reserve (w+(n+j)) (u+(t+v+16)+16) := by
  have hn : 1 ≤ n := by by_contra! h; interval_cases n; simp at hi
  have hx := ht.plus hv (by omega)
  have hg := hx.trans (Nat.mul_le_mul_left _
    (rate_mono (show N+(w+j) ≤ N+(w+n+j) by omega)))
  have he : t+128 ≤ n*rate (N+(w+n+j)) :=
    hi.trans (Nat.mul_le_mul_left _ (rate_mono (by omega)))
  have hu := Nat.add_le_add hg he
  rw [← Nat.add_mul] at hu
  apply le_trans (show u+(t+v+16)+16 ≤ u+v+(t+128) by omega)
  rw [← Nat.add_assoc w n j]
  apply hu.trans
  apply Nat.mul_le_mul_right
  have h₀ := Nat.le_mul_of_pos_right (reserve:ℕ) hn
  unfold speed reserve at *
  rw [Nat.mul_add,Nat.mul_add]
  omega

end Cmd

end Rank2.OnlineExposure

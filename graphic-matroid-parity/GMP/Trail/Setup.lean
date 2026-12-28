import GMP.Trail.Scan
import Mathlib.Tactic.Ring

/-!
# Setup contract

The same library supplies the order statistics, cut memberships
and levels for all later requests.
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

open GMP.Search GMP.Panels.Ancestry

variable {p : Bank} {d : Atlas} {z : Index}

variable {s : Source} {L : Library}

structure Proper (s : Source) (L : Library) : Prop where
  source : L.1 = s
  stored : Stored s L.2.2.1 s.1.size
  high : L.2.1 = Time.width s.1.size
  ready : Ready L.2.2 L.2.1

theorem index_eq (s : Source) :
    let w := beginAt s s.1.size
    indexByFirst s = (w.1.2,w.2+5+3*s.1.size) := by
  simp only [indexByFirst,blank,Cost.bind,Cost.size,Cost.extend,Cost.alloc,recRows,ret,beginAt,baseRows]
  exact Prod.ext rfl (by dsimp; omega)

theorem prepare_eq (s : Source) :
    let w := beginAt s s.1.size
    let y := build w.1.2.2
    prepare s = ((w.1.2.1,y.1),w.2+5+3*s.1.size+y.2+1) := by
  simp only [prepare,Cost.bind,index_eq,Cost.frame]

theorem prepare_spec : ∃ c, ∀ s, Distinct s →
    Proper s (prepare s).1 ∧ (prepare s).2 ≤ c * (1+s.1.size) * (1+Time.width s.1.size) := by
  obtain ⟨b,rate⟩ := packet_code.bounded
  obtain ⟨r,h⟩ := build_spec
  refine ⟨r+(b+20),fun s ok => ?_⟩
  obtain ⟨eq,a,c⟩ := scan_bound rate ok le_rfl
  obtain ⟨⟨k,u,j⟩,d⟩ := h (beginAt s s.1.size).1.2.2
  rw [a.size] at k d
  rw [prepare_eq]
  refine ⟨⟨eq,?_,k,j⟩,?_⟩
  · rw [u]
    exact a
  dsimp only
  rw [Nat.add_mul,Nat.add_mul]
  have bound := Nat.le_mul_of_pos_right ((b+20)*(1+s.1.size)) (Nat.zero_lt_one.trans_le
    (Nat.le_add_right 1 (Time.width s.1.size)))
  conv at bound => lhs; rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
  rw [Nat.add_mul] at c
  omega

end GMP.Trail

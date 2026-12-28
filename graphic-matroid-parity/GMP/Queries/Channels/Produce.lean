import GMP.Queries.Channels.Stride
import GMP.Queries.Stack.Delta

/-!
# Enumerating a rectangular array of thresholds

One call to the threshold routine per entry. Inactive entries
can be filled by zeros. The bound includes the size lookup,
integer arithmetic, allocation, writes and loop control.
-/

namespace GMP.Queries.Channels

open GMP.Cost GMP.Structures.Generation
open Anchor (Threshold)
open Keys (Bit)

abbrev Shape (Z : Type) := Z → Run (Z × ℕ × ℕ)
abbrev One (Z : Type) := WithState Z (ℕ × ℕ) ℕ

variable {Z : Type} {p : One Z} {m : Shape Z}
  {z : Z} {C K b : ℕ} {g : ℕ → ℕ → ℕ}

def single (p : One Z) : Generator (ℕ × Z) Threshold :=
  fun s =>
  Cost.bind (Cost.div s.2 s.1.1) fun c =>
  Cost.bind (Cost.mod s.2 s.1.1) fun j =>
  let r := frame p ((s.1.1,c),s.1.2,c,j)
  (((r.1.1.1,r.1.2.1),r.1.1.2,r.1.2.2),r.2)

def produce (m : Shape Z) (p : One Z) : Stack.Generate Z :=
  fun z =>
  Cost.bind (m z) fun r =>
  Cost.bind (Cost.mul r.2.1 r.2.2) fun n =>
  let v := frame (fill (single p) (0,0)) (n,n,r.2.2,r.1)
  ((v.1.2.1.2,v.1.1,v.1.2.2),v.2)

theorem single_checked (a : Checked Bit p) : Checked Bit (single p) := by
  certify_cost

theorem produce_checked (u : Checked Bit m) (a : Checked Bit p) :
    Checked Bit (produce m p) := by
  certify_cost [fill_checked (.pair .index .index) (single_checked a) (0,0)]

structure Emits (m : Shape Z) (p : One Z) (z : Z) (C K b : ℕ) (g : ℕ → ℕ → ℕ) : Prop where
  size : (m z).1 = (z,C,K)
  work : (m z).2 ≤ b
  cuts : ∀ c < C, ∀ j < K, (p (z,c,j)).1 = (z,g c j) ∧ (p (z,c,j)).2 ≤ b

theorem Emits.produce (a : Emits m p z C K b g) :
    let v := Channels.produce m p z
    v.1.1 = z ∧ ArrayOf v.1.2 C K g ∧ v.2 ≤ (C*K+1)*(b+11) := by
  have u : Calls (single p) (K,z) (C*K) (cell K g) (b+4) := by
    intro i hi
    obtain ⟨c,k⟩ := Keys.split_bound hi
    obtain ⟨v,t⟩ := a.cuts _ c _ k
    simp only [single,Cost.bind,Cost.div,Cost.mod,frame,v,cell]
    exact ⟨True.intro,by omega⟩
  obtain ⟨eq,valid,time⟩ := u.spec (0,0)
  have w := a.work
  simp only [Channels.produce,Cost.bind,Cost.mul,frame,a.size,eq]
  refine ⟨True.intro,⟨rfl,valid⟩,?_⟩
  rw [Nat.succ_mul]
  rw [Nat.add_assoc b 4 7,show (4:ℕ)+7 = 11 from rfl] at time
  omega

end GMP.Queries.Channels

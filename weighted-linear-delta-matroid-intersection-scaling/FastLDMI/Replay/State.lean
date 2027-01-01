import FastLDMI.Unroll.Path

/-! # Inductive invariant in the forward pass -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI
open Polar Arbor Unroll
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P Q : Input V K} {C R : V → Prop} {e : U → V} {X : Prop} {D : Finset V}
  {L M N O : Matrix V V K} {x y : Stripe V K} {q q' r r' : V → ℤ}

omit [Fintype V] [DecidableEq V] [Field K] in
theorem Arbor.Agrees.reverse (v : Agrees C q r L M) : Agrees C r q M L :=
  ⟨fun i p => (v.1 i p).symm,fun i j p u => (v.2 i j p u).symm⟩

omit [Fintype V] in
theorem Arbor.Stamp.congr (v : Stamp P Q C D q r L M X)
    (a : Agrees C q q' L O) (b : Agrees C r r' M N) : Stamp P Q C D q' r' O N X := by
  refine ⟨fun i t => by rw [a.1 i t,b.1 i t,v.parity i t],?_,?_⟩
  · intro W _ _ f s
    rw [b.matrix s]
    exact v.unit s
  intro W _ _ f s z
  rw [reserve_same a s] at z
  rw [reserve_same a s,reserve_same b s]
  exact v.step s z

omit [Fintype V] in
theorem Arbor.Stamp.left (v : Stamp P Q C D q r L M X)
    (a : Agrees C q q' L O) : Stamp P Q C D q' r O M X :=
  v.congr a ⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩

namespace Replay

def marked (m : V → V) (A : Matrix V V K) : Matrix V V K :=
  Matrix.of fun i j => if m i = m j then 0 else A i j

def snapshot (y : Stripe V K) (A : Matrix V V K) : Store V K :=
  ⟨⟨y.m,y.q,marked y.m A⟩,y.nodes⟩

structure Match (P Q : Input V K) (D : Finset V) (x y : Stripe V K)
    (L N : Matrix V V K) : Prop where
  fixed : ∀ i, y.m (y.m i) = y.m i
  same : ∀ i j, y.m i = y.m j ↔ x.m i = x.m j
  block : LocalTo x.m N
  stamp : ∀ i, Stamp P Q (group x i) D x.q y.q L N
    (Real Q (group x i) (y.m i) y.q N (y.nodes (y.m i)))

def Seen (Q : Input V K) (x : Stripe V K) (N A : Matrix V V K) (C : V → Prop) :=
  ∀ i j, C i → C j → x.m i ≠ x.m j → A i j = Table.inBasis N (-Q.mat) i j

namespace Match
variable (a : Match P Q D x y L N)
include a

theorem unit : IsUnit N.det := by
  apply a.block.unit
  intro i
  by_cases t : ∃ j, x.m j = i
  · obtain ⟨j,rfl⟩ := t
    exact (a.stamp j).unit (Span.subtype _)
  rw [unit_iff]
  exact fun _ _ => funext fun j => (t ⟨j.val,j.property⟩).elim

omit [Fintype V] in
theorem project (i : V) : x.m (y.m i) = x.m i := (a.same _ _).mp (a.fixed i)

end Match

end Replay
end
end FastLDMI

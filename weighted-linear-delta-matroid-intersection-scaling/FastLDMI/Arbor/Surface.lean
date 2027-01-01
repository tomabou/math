import FastLDMI.Arbor.Store

/-! # Partition, readout and exposure laws for a forest layer -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V K U : Type} [Field K] [DecidableEq V]
  {P : Input V K} {C D : V → Prop} {h i j : V}
  {L M : Matrix V V K} {x : Bed V K} {q : V → ℤ}

namespace Surface
variable (a : Surface P C x L)
include a

theorem internal (p : C i) : C (x.m i) := (a.faces i p).center.1
theorem same (p : C i) : x.m (P.mate i) = x.m i := ((a.faces i p).mate i ⟨p,rfl⟩).2
theorem mate (p : C i) : C (P.mate i) := ((a.faces i p).mate i ⟨p,rfl⟩).1
theorem parity (p : C i) : x.q (x.m i) % 2 = x.q i % 2 :=
  (a.faces i p).parity i ⟨p,rfl⟩

theorem isolated (p : C i) (t : P.mate i = i) (v : C j) (m : x.m j = x.m i) : j = i :=
  ((a.faces i p).isolated i ⟨p,rfl⟩ t _ ⟨v,m⟩).symm

theorem single (p : C i) (t : P.mate i = i) : x.m i = i :=
  a.isolated p t (a.internal p) (a.fixed _ p)

variable [Fintype U] [DecidableEq U] {e : U → V} (s : Span C e)
include s

omit [Fintype U] [DecidableEq U] in
theorem localMap : LocalTo (x.m ∘ e) (L.submatrix e e) :=
  fun {i j} n => a.block _ _ (s.mem i) (s.mem j) n

omit [Fintype U] [DecidableEq U] in
theorem span (i : U) :
    Span (region C x.m (x.m (e i))) (fun j : Part (x.m ∘ e) (x.m (e i)) => e j.val) :=
  s.fiber x.m _

omit [Fintype U] [DecidableEq U] in
theorem mates (i j : U) (v : e j = P.mate (e i)) : (x.m ∘ e) i = (x.m ∘ e) j := by
  simp only [Function.comp_apply,v,a.same (s.mem i)]

omit [Fintype U] [DecidableEq U] in
theorem allowed : Respects (-(x.q ∘ e)) (x.q ∘ e) (x.B.submatrix e e) :=
  fun {i j} n => a.price _ _ (s.mem i) (s.mem j) n

theorem piece_unit (k : V) : IsUnit (piece (x.m ∘ e) (L.submatrix e e) k).det := by
  by_cases z : ∃ i, (x.m ∘ e) i = k
  · obtain ⟨i,rfl⟩ := z
    exact (a.faces _ (s.mem i)).unit (a.span s i)
  rw [unit_iff]
  exact fun _ _ => funext fun i => (z ⟨_,i.property⟩).elim

variable [Fintype V]

theorem unit : IsUnit (L.submatrix e e).det := (a.localMap s).unit (a.piece_unit s)

theorem assemble :
    (Table.join (x.m ∘ e) (P.pieces e x.q L (x.m ∘ e))).act (slide (x.B.submatrix e e)) =
      P.tile e x.q L :=
  P.join_tile _ _ _ _ (a.mates s) (a.localMap s) (a.unit s) (a.contact s)

omit [Fintype V] in
theorem skew (b : Alt P.mat) : Alt (x.B.submatrix e e) := by
  have c := Table.inBasis_alt (alt_neg
    (show Alt (P.mat.submatrix e e) from ⟨fun _ => b.diag _,fun _ _ => b.skew _ _⟩))
    (L.submatrix e e)
  rw [a.contact s]
  constructor
  · intro i; simp [exterior]
  intro i j
  by_cases z : x.m (e i) = x.m (e j)
  · simp [exterior,z]
  simp [exterior,z,Ne.symm z,c.skew i j]

end Surface

end
end FastLDMI.Arbor

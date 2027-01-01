import FastLDMI.Repair.Pair

/-! # Rebuilding a layer indexed by the old centers -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P Q : Input V K} {C : V → Prop} {h : V} {e : U → V}
  {L M : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}

/-- Off-diagonal entries are represented in the child bases. The
price bound is not assumed until the downward pass. -/
structure Overlay (Q : Input V K) (C : V → Prop) (x : Bed V K)
    (y : Store V K) (M : Matrix V V K) : Prop where
  fixed : ∀ i, C i → y.m (y.m i) = y.m i
  same : ∀ i j, C i → C j → (y.m i = y.m j ↔ x.m i = x.m j)
  block : ∀ i j, C i → C j → M i j ≠ 0 → x.m i = x.m j
  contact : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → y.B.submatrix e e = exterior (x.m ∘ e) (M.submatrix e e) (Q.mat.submatrix e e)

def Fresh (Q : Input V K) (C : V → Prop) (x : Bed V K)
    (y : Store V K) (M : Matrix V V K) (i : V) :=
  Real Q (region C x.m (x.m i)) (y.m i) y.q M (y.nodes (y.m i))

def Copies (P Q : Input V K) (C : V → Prop) (D : Finset V) (x : Bed V K)
    (y : Store V K) (L M : Matrix V V K) :=
  ∀ i, C i → Stamp P Q (region C x.m (x.m i)) D x.q y.q L M (Fresh Q C x y M i)

namespace Overlay
variable (o : Overlay Q C x y M)
include o

omit [Fintype V] in
theorem region_eq {i : V} (p : C i) : region C y.m (y.m i) = region C x.m (x.m i) := by
  ext j; exact and_congr_right fun u => o.same _ _ u p

omit [Fintype V] [DecidableEq U] in
theorem localMap (s : Span C e) : LocalTo (name (x.m ∘ e)) (M.submatrix e e) :=
  fun {i j} n => name_eq.mpr (o.block _ _ (s.mem i) (s.mem j) n)

variable (a : Switch P Q D) (u : Surface P C x L)
    (c : Copies P Q C D x y L M) (s : Span C e)

include u c s
omit [Fintype V] in
theorem unit : IsUnit (M.submatrix e e).det := by
  apply (o.localMap s).unit
  intro j
  have t := c _ (u.name_center s j).1
  rw [(u.name_center s j).2] at t
  exact t.unit (u.child s j)

omit u c [Fintype V] in
theorem between : Between (name (x.m ∘ e)) (y.B.submatrix e e) := by
  intro i j b
  rw [o.contact s]
  exact if_pos (name_eq.mp b)

include a
omit u c [Fintype V] in
theorem skew : Alt (y.B.submatrix e e) := by
  have t := Table.inBasis_alt (alt_neg (skew_sub a.new e)) (M.submatrix e e)
  rw [o.contact s]
  constructor
  · intro i; simp [exterior]
  intro i j
  by_cases w : x.m (e i) = x.m (e j)
  · simp [exterior,w]
  simp [exterior,w,Ne.symm w,t.skew i j]

theorem assemble :
    (Table.join (name (x.m ∘ e)) (Q.parts e y.q M (name (x.m ∘ e)))).act
      (slide (y.B.submatrix e e)) = Q.reserve e y.q M := by
  apply Q.combine
  · rw [a.mate]; exact fun i j d => name_eq.mpr (u.mates s i j d)
  · exact o.localMap s
  · exact o.unit u c s
  rw [o.contact s]; ext; simp [exterior]

omit c [DecidableEq U] in
theorem finish (b : ∀ j : Names (x.m ∘ e), Fresh Q C x y M j.val)
    (p : Respects (-(y.q ∘ e)) (y.q ∘ e) (y.B.submatrix e e)) :
    Forest Q C y M := by
  have r (i) (v : C i) :
      Real Q (region C y.m (y.m i)) (y.m i) y.q M (y.nodes (y.m i)) := by
    rw [o.region_eq v]
    obtain ⟨k,g⟩ := s.fill i v
    have t := b (name (x.m ∘ e) k)
    have w := (o.same _ _ (u.internal v) v).mpr (u.fixed _ v)
    simp only [Fresh,name_val,Function.comp_apply,g,u.fixed _ v,w] at t
    exact t
  refine ⟨⟨o.fixed,fun i v => (r i v).face a.new,?_,?_,?_⟩,r⟩
  · exact fun i j v w n => (o.same _ _ v w).mpr (o.block i j v w n)
  · intro i j v w n
    obtain ⟨i,rfl⟩ := s.fill _ v
    obtain ⟨j,rfl⟩ := s.fill _ w
    exact @p i j n
  intro W _ _ f z
  rw [o.contact z]
  ext i j; simp only [exterior,of_apply,Function.comp_apply,o.same _ _ (z.mem i) (z.mem j)]

end Overlay
end
end FastLDMI.Arbor

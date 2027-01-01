import FastLDMI.Repair.Overlay

/-! # Simultaneous update of all children at a merge -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P Q : Input V K} {C : V → Prop} {h : V} {e : U → V}
  {L M : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}

def comparisons (P Q : Input V K) (D : Finset V) (e : U → V)
    (L M : Matrix V V K) (x : Bed V K) : Changes (name (x.m ∘ e)) K :=
  fun i => contrast P Q (fun j : Part (name (x.m ∘ e)) i => e j.val) L M D

def layerMap (P Q : Input V K) (D : Finset V) (e : U → V)
    (L M : Matrix V V K) (x : Bed V K) (y : Store V K) :=
  slide (y.B.submatrix e e) * weave (name (x.m ∘ e)) (comparisons P Q D e L M x) *
    (slide (x.B.submatrix e e))⁻¹

namespace Overlay
variable (o : Overlay Q C x y M) (a : Switch P Q D) (u : Surface P C x L)
    (c : Copies P Q C D x y L M) (s : Span C e)
    (z : (P.reserve e x.q L).Attains (partOf e D))
include a u c s z

theorem child (j : Names (x.m ∘ e)) :
    Table.Up (slices P e x L j) (Q.parts e y.q M (name (x.m ∘ e)) j)
      (cut (name (x.m ∘ e)) j (partOf e D)) (comparisons P Q D e L M x j)
      (Fresh Q C x y M j.val) := by
  have k := c _ (u.name_center s j).1
  rw [(u.name_center s j).2] at k
  obtain ⟨R,p⟩ := k.step (u.child s j) (u.descend s a.old z j)
  rw [partOf_cut]
  rw [canonical (u.parts_safe s a.old j) p] at p
  exact p

theorem isos : ∀ j, Iso (comparisons P Q D e L M x j) :=
  fun j => (child a u c s z j).approx.iso

include o

theorem up : Table.Up (P.reserve e x.q L) (Q.reserve e y.q M) (partOf e D)
    (layerMap P Q D e L M x y) (Forest Q C y M) := by
  have w := Table.join_up (child a u c s z)
  have p := Table.merge_up w (isos a u c s z)
    (slide_preserves (u.skew s a.old) (u.allowed s)) (o.skew a s) (o.between s)
  rw [u.reserve s,o.assemble a u c s] at p
  exact p.map fun t => o.finish a u s t.1 t.2

omit s z in
theorem stamp : Stamp P Q C D x.q y.q L M (Forest Q C y M) :=
  ⟨fun i v => (c i v).parity _ ⟨v,rfl⟩,o.unit u c,fun {_} _ _ {_} s z =>
    ⟨_,o.up a u c s z⟩⟩

end Overlay
end
end FastLDMI.Arbor

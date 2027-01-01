import FastLDMI.RidgeTag.Bridge
import FastLDMI.Repair.Root

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.RidgeTag
open Polar Bundle Arbor Unroll
noncomputable section
variable {V K U W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
  {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V} {d : W → V}
  {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
  {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ : Twig V K} {i j : V}
  {X : Prop}


def Children (Q : Input V K) (C : V → Prop) (D : Finset V) (y : Store V K) (M : Matrix V V K) :=
  ∀ i, C i → Small.Marked Q D (region C y.m (y.m i)) (y.m i) y.q M (y.nodes (y.m i))

abbrev Attached (Q : Input V K) (C : V → Prop) (D : Finset V) (x : Bed V K)
    (y : Store V K) (M : Matrix V V K) (i : V) :=
  Small.Marked Q D (region C x.m (x.m i)) (y.m i) y.q M (y.nodes (y.m i))

def CopiesOf (P Q : Input V K) (C : V → Prop) (D : Finset V) (x : Bed V K) (y : Store V K)
    (L M : Matrix V V K) :=
  ∀ i, C i → Stamp P Q (region C x.m (x.m i)) D x.q y.q L M (Attached Q C D x y M i)

variable (o : Overlay Q C x y M) (a : Switch P Q D) (u : Surface P C x L)
    (c : Copies P Q C D x y L M) (t : CopiesOf P Q C D x y L M) (s : Span C e)
    (z : (P.reserve e x.q L).Attains (partOf e D))
include a u s t z

theorem child (j : Names (x.m ∘ e)) :
    Table.Up (slices P e x L j) (Q.parts e y.q M (name (x.m ∘ e)) j)
      (cut (name (x.m ∘ e)) j (partOf e D)) (comparisons P Q D e L M x j)
      (Attached Q C D x y M j.val) := by
  have k := t _ (u.name_center s j).1
  rw [(u.name_center s j).2] at k
  obtain ⟨R,p⟩ := k.step (u.child s j) (u.descend s a.old z j)
  rw [partOf_cut]
  rw [canonical (u.parts_safe s a.old j) p] at p
  exact p

include o c

theorem up : Table.Up (P.reserve e x.q L) (Q.reserve e y.q M) (partOf e D)
    (layerMap P Q D e L M x y) (Children Q C D y M) := by
  have w := Table.join_up (child a u t s z)
  have p := Table.merge_up w (Overlay.isos a u c s z)
    (slide_preserves (u.skew s a.old) (u.allowed s)) (o.skew a s) (o.between s)
  rw [u.reserve s,o.assemble a u c s] at p
  refine p.map fun b i v => ?_
  rw [o.region_eq v]
  obtain ⟨k,g⟩ := s.fill i v
  have t := b.1 (name (x.m ∘ e) k)
  have w := (o.same _ _ (u.internal v) v).mpr (u.fixed _ v)
  simp only [Attached,name_val,Function.comp_apply,g,u.fixed _ v,w] at t
  exact t

omit s z in
theorem stamp : Stamp P Q C D x.q y.q L M (Children Q C D y M) :=
  ⟨fun i v => (c i v).parity _ ⟨v,rfl⟩,o.unit u c,fun {_} _ _ {_} s z =>
    ⟨_,up o a u c t s z⟩⟩


end
end FastLDMI.RidgeTag

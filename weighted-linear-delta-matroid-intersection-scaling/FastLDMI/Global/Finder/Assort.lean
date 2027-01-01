import FastLDMI.Global.Finder.Inherited

/-! # Reconstruction of branchwise preservation from child comparisons -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
namespace Quiet
open Unroll Replay
variable {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V}
    {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
    {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ σ : Twig V K} {i j : V}
    {X : Prop} {B Z Y : Stripe V K} {s : Event V K} {act : Replay.Action V K}

variable {a : V → Twig V K}
def At (D : Finset V) (C : V → Prop) (x : Bed V K) (a : V → Twig V K)
    (y : Store V K) (i : V) :=
  Retains D (region C x.m (x.m i)) (x.m i) (y.m i) (a (x.m i)) (y.nodes (y.m i))
def AllAt (D : Finset V) (C : V → Prop) (x : Bed V K) (a : V → Twig V K)
    (y : Store V K) := ∀ i, C i → At D C x a y i
def Access (P Q : Input V K) (C : V → Prop) (D : Finset V) (x : Bed V K)
    (a : V → Twig V K) (y : Store V K) (L M : Matrix V V K) :=
  ∀ i, C i → Stamp P Q (region C x.m (x.m i)) D x.q y.q L M (At D C x a y i)

variable (o : Overlay Q C x y M) (sw : Switch P Q D) (u : Surface P C x L)
    (c : Copies P Q C D x y L M) (t : Access P Q C D x a y L M) (v : Span C e)
    (z : (P.reserve e x.q L).Attains (partOf e D))
include sw u v t z

theorem child (j : Names (x.m ∘ e)) :
    Table.Up (slices P e x L j) (Q.parts e y.q M (name (x.m ∘ e)) j)
      (cut (name (x.m ∘ e)) j (partOf e D)) (comparisons P Q D e L M x j)
      (At D C x a y j.val) := by
  have k := t _ (u.name_center v j).1
  rw [(u.name_center v j).2] at k
  obtain ⟨R,p⟩ := k.step (u.child v j) (u.descend v sw.old z j)
  rw [partOf_cut]
  rw [canonical (u.parts_safe v sw.old j) p] at p
  exact p

include o c

theorem ascent : Table.Up (P.reserve e x.q L) (Q.reserve e y.q M) (partOf e D)
    (layerMap P Q D e L M x y) (AllAt D C x a y) := by
  have w := Table.join_up (child sw u t v z)
  have p := Table.merge_up w (Overlay.isos sw u c v z)
    (slide_preserves (u.skew v sw.old) (u.allowed v)) (o.skew sw v) (o.between v)
  rw [u.reserve v,o.assemble sw u c v] at p
  refine p.map fun b i r => ?_
  obtain ⟨k,g⟩ := v.fill i r
  have t := b.1 (name (x.m ∘ e) k)
  have w := (o.same _ _ (u.internal r) r).mpr (u.fixed _ r)
  simp only [At,name_val,Function.comp_apply,g,u.fixed _ r,w] at t
  exact t

omit v z in
theorem stamp : Stamp P Q C D x.q y.q L M (AllAt D C x a y) :=
  ⟨fun i r => (c i r).parity _ ⟨r,rfl⟩,o.unit u c,fun {_} _ _ {_} v z =>
    ⟨_,ascent o sw u c t v z⟩⟩

end Quiet

end
end FastLDMI.Global.Finder

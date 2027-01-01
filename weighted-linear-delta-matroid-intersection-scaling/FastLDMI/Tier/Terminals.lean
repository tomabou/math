import FastLDMI.Tier.Sheet

/-!
# Closing a compressed sheet on arbitrary singleton axes
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V} {a : W → U}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {t : Finset V}

def tables (P : Book V K) (x : Bed V K) (M : Polar.Change V K) (t : Finset V) :=
  P.parts id (flipPrice x.q t) M (name x.m)

def assembly (P : Book V K) (x : Bed V K) (M : Polar.Change V K) (t : Finset V) :=
  Table.join (name x.m) (tables P x M t)

namespace Sheet
variable (z : Sheet P All x M)

def ports : Heads (name x.m) := fun i =>
  ⟨i.val,(name_is ..).mpr (by
    obtain ⟨j,_,v⟩ := mem_image.mp i.property
    rw [← v]; exact z.fixed j trivial)⟩

@[simp] theorem hub : Port.hub z.ports = x.m := rfl

include z
theorem cluster (i : Names x.m) : Cluster P (region All x.m i.val) i.val x.q M :=
  z.named (Span.all V) i

theorem equation (t : Finset V) :
    assembly P x M t = P.tile id (flipPrice x.q t) M :=
  z.merge (Span.all V) _

theorem map (t : Finset V) : (assembly P x M t).map = M := by
  rw [z.equation]; exact block_id _

theorem terminal (s : Singles P.toInput t) (j : Names x.m)
    (k : Polar.Part (name x.m) j) (p : k.val ∈ t) :
    (tables P x M t j).SameLaw (Table.terminal K ((flipPrice x.q t) ∘ Subtype.val)) := by
  have m : x.m k.val = j.val := congrArg Subtype.val k.property
  have a := z.single trivial (s _ p)
  have d : P.mate j.val = j.val := (a.symm.trans m) ▸ s _ p
  exact (z.cluster j).point d (child (Span.all V) (x := x) j) _

theorem full (s : Singles P.toInput t) (j : Names x.m) :
    (tables P x M t j).Good (z.ports j) := by
  by_cases d : ∃ i : Polar.Part (name x.m) j, i.val ∈ t
  · obtain ⟨i,p⟩ := d
    refine (z.terminal s j i p).good (Table.terminal_good _ _ _ fun k => ?_)
    have w := (z.cluster j).isolated _ (⟨trivial,congrArg Subtype.val i.property⟩ :
      region All x.m j.val i.val) (s _ p)
    exact Subtype.ext ((w _ ⟨trivial,congrArg Subtype.val k.property⟩).symm.trans
      (w _ (z.cluster j).center))
  have e : flipPrice x.q t ∘ (Subtype.val : Polar.Part (name x.m) j → V) = x.q ∘ Subtype.val :=
    funext fun i => if_neg (fun n => d ⟨i,n⟩)
  change (P.tile Subtype.val (flipPrice x.q t) M).Good _
  rw [Book.tile,e]
  exact (z.cluster j).good (child (Span.all V) (x := x) j) _ rfl

theorem commutes (s : Singles P.toInput t) :
    turn K t * (assembly P x M t).map = (assembly P x M t).map * turn K t := by
  change turn K t * weave (name x.m) (fun j => (tables P x M t j).map) = _
  change _ = weave (name x.m) (fun j => (tables P x M t j).map) * turn K t
  rw [← weave_turn (name x.m),weave_mul,weave_mul]
  congr 1
  funext j
  by_cases e : cut (name x.m) j t = ∅
  · rw [e,turn_empty,one_mul,mul_one]
  obtain ⟨k,p⟩ := nonempty_iff_ne_empty.mpr e
  have r : (tables P x M t j).map = 1 := (z.terminal s j k ((mem_cut _).mp p)).map
  rw [r,mul_one,one_mul]

theorem safe (s : Singles P.toInput t) : (assembly P x M t).Root t x.B := by
  refine ⟨Table.safe_join (fun i => (z.full s i).toSafe),z.alt (Span.all V),?_⟩
  change Respects (-flipPrice (flipPrice x.q t) t) (flipPrice (flipPrice x.q t) t) x.B
  rw [flip_twice]
  exact z.allowed (Span.all V)

theorem covered (i : Names x.m) :
    Covers (tables P x M ∅ i) (P.quiet Subtype.val) (z.ports i) (emptyPlane _ _) := by
  have y : flipPrice x.q ∅ = x.q := by ext i; simp [flipPrice]
  rw [tables,y]
  exact (z.cluster i).covered (child (Span.all V) (x := x) i) _ rfl

end Sheet

end
end FastLDMI.Tier

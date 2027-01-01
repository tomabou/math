import FastLDMI.Shoal.Tape

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Shoal
open Arms Polar Port Gale Coast Star
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}


/-- Inclusion on the side and improvement in the heavy component.
The comparison is defined on sets of axes. -/
structure More (H : Finset V) (l : List V) (s t : Finset V) : Prop where
  out : ∀ i ∈ s, i ∉ H → i ∈ t
  arm : ∀ i ∈ s, i ∈ l → ∃ j ∈ t, j ∈ l ∧ l.idxOf j ≤ l.idxOf i

omit [Fintype V] in
theorem More.refl (H : Finset V) (l : List V) (s : Finset V) :
    More H l s s := ⟨fun _ k _ => k,fun i k v => ⟨i,k,v,le_rfl⟩⟩

def Won (h : V → V) (B : Matrix V V K) (A : Site V K) (g : V → K) (s : Finset V) :=
  Coast.Real h A.zone s ∧ KernelTest B s A.normal g

def Best (H : Finset V) (l : List V) (h : V → V) (B : Matrix V V K) (A : Site V K)
    (g : V → K) (s : Finset V) :=
  Won h B A g s ∧ ∀ t, More H l s t → Won h B A g t → s = t

structure Trial (h : V → V) (s : Finset V) (l : List V) (i : V) (u : Finset V) : Prop where
  arm : i ∈ l
  sub : u ⊆ s
  shape : Shape h u

def axis (B : Matrix V V K) (i : V) (u : Finset V) :=
  if u = ∅ then unitVec K i else echo B u (B i)

namespace Trial
variable (z : Plan h q B A p H l r P t)
include z

theorem packet (w : Trial h t l i u) (v : u ≠ ∅) : Packet q t u :=
  ⟨w.sub,(z.tail.other.sub w.sub).shape.mp w.shape,nonempty_iff_ne_empty.mpr v⟩

theorem ok (w : Trial h t l i u) :
    Coast.Real h (H ∪ t) ({p,i} ∪ u) ∧
    Twin B ({p,i} ∪ u) (unitVec K p) (axis B i u) := by
  obtain ⟨k,m⟩ := (z.fielding.mem i).mp w.arm
  refine ⟨z.tail.append k m w.sub w.shape,?_⟩
  by_cases e : u = ∅
  · subst u;simpa [axis] using z.tail.twin k m
  rw [axis,if_neg e]
  exact z.tail.wedge k m ⟨w.sub,w.shape,nonempty_iff_ne_empty.mpr e⟩

theorem extract (x : Coast.Real h (H ∪ t) s) (d : ¬Disjoint s H) :
    ∃ i u, Trial h t l i u ∧ s = {p,i} ∪ u := by
  obtain ⟨i,n,k,e⟩ := z.tail.pack x d
  exact ⟨_,_,⟨(z.fielding.mem _).mpr ⟨n,k⟩,inter_subset_right,
    x.legal.meet z.calm.fix z.tail.calm_side.whole⟩,e⟩

theorem many (b : TJ.Many.Rule q B t ∅ m l B F j₀) (a : Fin n) :
    Trial h t l (j₀ a) (F.pick a) := by
  obtain ⟨w,u⟩ := b.pick a
  exact ⟨u,w.sub,(z.tail.other.sub w.sub).shape.mpr w.whole⟩

end Trial


end
end FastLDMI.Shoal

import FastLDMI.Arms.TF.Gate

/-! # Passing back and forth through the terminal position -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

def Success (h : V → V) (B : Matrix V V K) (A : Site V K)
    (g : V → K) (s : Finset V) :=
  Packet h A.zone s ∧ KernelTest B s A.normal g

def Maximal (h : V → V) (B : Matrix V V K) (A : Site V K)
    (g : V → K) (s : Finset V) :=
  Success h B A g s ∧ ∀ t, s ⊆ t → Success h B A g t → s = t

namespace Gate

theorem realize (k : Gate h B A g v d P X u C) (n : i ∈ X.via) (p : Pass C v g X i a) :
    ∃ j ∈ X.via, i ≤ j ∧ ∃ b E, Virtual B v P b E ∧ Beats b a ∧
      Success h B A g (decode d b j) := by
  obtain ⟨D,q,z⟩ := (k.iff n).mp p
  obtain ⟨r,w⟩ := value_right A.normal g D X.site.base
  rw [w] at z
  obtain ⟨j,y,h,l⟩ := k.inlet.down _ n _ z
  rw [← w] at l
  obtain ⟨b,E,e,b',o,F,m⟩ := q.rise k.ready k.aligned l
  have d := k.access e (k.inlet.real _ y)
  exact ⟨j,y,h,b,F,m,o,d.1,d.2.mpr b'⟩

theorem improve (k : Gate h B A g v d P X u C) (n : i ∈ X.via)
    (q' : Virtual B v P a D) (l : decode d a i ⊆ s) (z : Success h B A g s) :
    ∃ j ∈ X.via, i ≤ j ∧ ∃ b, Pass C v g X j b ∧ Beats b a ∧
      (i = j → a = b → decode d a i = s) := by
  have p := k.inlet.real _ n
  obtain ⟨x,r⟩ := p.nonempty
  have y := not_disjoint_iff.mpr ⟨x,l (mem_union_right _ r),p.sub r⟩
  obtain ⟨q,t,E,e,o,rfl,w⟩ := k.unpack z.1 z.2 y
  have g' : gather d a ⊆ q := by
    intro j m
    have h := (mem_sdiff.mp ((q'.available.decoded k.ready k.march) m)).2
    exact (mem_union.mp (l (mem_union_left _ m))).resolve_right
      (fun z => h (mem_union_left _ (o.sub z)))
  have d' : d i ⊆ t := by
    intro j m
    exact (mem_union.mp (l (mem_union_right _ m))).resolve_left
      (fun z => (mem_sdiff.mp ((tape_part e k.march).1 z)).2
        (mem_union_left _ (p.sub m)))
  obtain ⟨r,c⟩ := value_right A.normal g E X.site.base
  rw [c] at w
  obtain ⟨j,y,h,r,b⟩ := k.inlet.up _ n _ o d' _ w
  rw [← c] at r
  obtain ⟨d,F,j',w,e',a'⟩ := q'.expand k.ready k.aligned k.march e g' r
  exact ⟨j,y,h,d,(k.iff y).mpr ⟨F,j',w⟩,e',fun h m => by rw [decode,b h,a' m]⟩

theorem fail (k : Gate h B A g v d P X u C)
    (z : ∀ i ∈ X.via, ∀ a, ¬Pass C v g X i a) :
    Later h B A g (X.site.zone ∪ u) := by
  intro s p w m
  have y : ¬Disjoint s X.site.zone :=
    fun h => w (disjoint_union_right.mpr ⟨h,by_contra fun c => k.later _ p c m⟩)
  obtain ⟨q,t,E,e,o,_,l⟩ := k.unpack p m y
  obtain ⟨r,w⟩ := value_right A.normal g E X.site.base
  rw [w] at l
  obtain ⟨j,n,v⟩ := k.inlet.covers _ o _ l
  rw [← w] at v
  obtain ⟨b,F,j',w,_,_⟩ := (Virtual.empty P).expand k.ready k.aligned k.march e
    (by simp [gather]) v
  exact z j n b ((k.iff n).mpr ⟨F,j',w⟩)

end Gate
end FastLDMI.Arms.TF

import FastLDMI.Tier.Service.Ready
import FastLDMI.Tier.Tiny.Areas

/-! # A visible shallow root at width zero is an ordinary small patch -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}

variable {δ : ℤ} {w w' : Work V K} {R : Matrix V V K} {l : List V}
    {E : Matrix (V ⊕ V) V K} {g : V → V} {S : Finset V}

variable {alg : FastLDMI.Small.Patch V (V ⊕ V) K} {t : ℕ}


open Traverse Isle

theorem short_root {v : Twig V K}
    (s : Stored P Y (inside C) h q L v) (e : 3 ≤ m)
    (p : Flux.Path (Service.toDepth m 0) i (inside C) 0 v) :
    C.card < m := by
  cases s with
  | point a t =>
    have d : C = {h} := by ext j; rw [mem_singleton]; exact t.singleton j
    rw [d,card_singleton]; omega
  | pair a t =>
    have d : C = {h,P.mate h} := by ext j; rw [mem_insert,mem_singleton]; exact t.two j
    rw [d]
    have b := card_insert_le h ({P.mate h}:Finset V); rw [card_singleton] at b; omega
  | fork b _ | held b _ =>
    by_contra! y
    have f : m ≤ Inventory.size (inside C) := by
      rw [Track.measure (c:=inside C) (C:=C) (fun _ => Iff.rfl)]
      exact y
    rw [Flux.Path] at p
    have q := p.1 f 0 rfl
    have r := b.positive
    omega

def Short (m : ℕ) (x : Store V K) (Y : Bin V K) (J : Finset V) :=
  ∀ i ∈ J, ∃ j, x.m j = x.m i ∧ Flux.Readable (Service.toDepth m 0) (beginFrom x Y) j

theorem Short.bound (u : Short m x Y J) (z : Cache P Y All x L)
    (e : 3 ≤ m) (h : V) (t : (J ∩ area x.m h).Nonempty) :
    (area x.m h).card < m := by
  obtain ⟨i,t⟩ := t
  obtain ⟨a,b⟩ := mem_inter.mp t
  obtain ⟨j,p,w⟩ := u i a
  have k : x.m j = h := p.trans (mem_area.mp b)
  subst h
  have r := z.stored j trivial
  rw [←partOf_all] at r
  refine short_root r e (i:=j) ?_
  change Flux.Path _ _ (partOf x.m (x.m j)) _ _
  rw [part_at x Y j]
  exact w.2

end
end FastLDMI.Tier.Tiny

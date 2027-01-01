import FastLDMI.Tier.Trail.History
import FastLDMI.Tier.Tiny.Rejoin

/-! # Small root components contain no sealed packets -/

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


open Isle Traverse

theorem cut (z : Cache P Y All x L) : Cache P Y All (setB x 0) L := by
  refine replaceB z ⟨fun _ => rfl,fun i j => ?_⟩ (fun _ _ _ => rfl) ?_
  · exact neg_zero.symm
  intro i j a; exact (a rfl).elim

theorem owned (z : Cache P Y All x L) (h : V) :
    Inventory.Closed All Y (partOf x.m h) := by
  intro i j _ b
  have e := ((z.stored _ trivial).inside (i:=i) ⟨trivial,rfl⟩ b).2
  exact partOf_closed _ _ e.symm

theorem emptyOn (z : Cache P Y All x L) (p : Inventory.Account m Y All a b)
    (t : (area x.m h).card < m) :
    EmptyOn Y (partOf x.m h) := by
  obtain ⟨_,_,_,_,k,_⟩ := p.split (owned z h)
  have e : (fun i => All i ∧ partOf x.m h i) = partOf x.m h := by
    ext; simp [All]
  rw [e] at k
  refine k.small ?_
  rw [Track.measure (c:=partOf x.m h) (C:=area x.m h) (fun _ => Iff.rfl)]
  exact t

theorem part_at (x : Store V K) (Y : Bin V K) (i : V) :
    partOf x.m (x.m i) = Rewrite.cell (beginFrom x Y) i := by
  ext j; exact belongs

theorem roots_of_bound
    (z : Cache P Y All x L) (p : Inventory.Account m Y All a b)
    (n : Normal m Y All x) (e : Clear Y All x δ)
    (v : Raise P Q D J) (u : Q = payment P Q.pay)
    (t : History m D P.mate P.pay Y (beginFrom x Y))
    (k : ∀ h, (J ∩ area x.m h).Nonempty → (area x.m h).card < m) :
    Roots m δ P Q Y (setB x 0) L D J := by
  refine ⟨cut z,n,e,rfl,v,u,?_⟩
  intro h l
  have w := k h l
  obtain ⟨i,a⟩ := l
  have d : x.m i = h := mem_area.mp (mem_inter.mp a).2
  subst h
  constructor
  · refine ⟨?_,?_,emptyOn (x:=x) z p w,fun _ t => mem_area.mp t,fun _ _ _ _ => rfl,w⟩
    · change Stored P Y (partOf x.m _) _ _ _ _
      rw [partOf_all]; exact z.stored i trivial
    change Clipped m Y (partOf x.m _) _ _
    rw [partOf_all]; exact n i trivial
  change Tag m D P.mate P.pay (partOf x.m (x.m i)) _ _ _
  rw [part_at x Y i]
  exact t.tags i

end
end FastLDMI.Tier.Tiny

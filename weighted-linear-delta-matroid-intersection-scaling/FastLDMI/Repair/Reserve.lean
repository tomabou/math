import FastLDMI.World.Table
import FastLDMI.Rebuild.Metric

/-!
# Allowing both choices at the isolated terminals

Only an equality pivot needs these two choices. At every ordinary
branch the table coincides with the original physical table. At a
single terminal the exposing cost is exactly the current price.
-/
open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V K U I : Type} [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [Fintype I] [DecidableEq I]

def partOf (e : U → V) (D : Finset V) := univ.filter fun i => e i ∈ D

@[simp] theorem partOf_mem {e : U → V} {D : Finset V} {i : U} :
    i ∈ partOf e D ↔ e i ∈ D := by simp [partOf]

theorem partOf_cut (e : U → V) (D : Finset V) (g : U → I) (j : I) :
    cut g j (partOf e D) = partOf (fun i : Part g j => e i.val) D := by
  ext; simp [mem_cut]

theorem partOf_id [Fintype V] (D : Finset V) : partOf id D = D := by ext; simp

theorem partOf_flip (e : U → V) (D : Finset V) (q : V → ℤ) :
    flipPrice q D ∘ e = flipPrice (q ∘ e) (partOf e D) := by
  ext; simp [flipPrice]

namespace Input
variable (P : Input V K) (e : U → V) (q : V → ℤ) (L : Matrix V V K)

def toll (i : V) := if P.mate i = i then q i else P.pay i

def sealedSet (J : Finset U) := ∀ i ∈ J, ∃ j ∈ J, e j = P.mate (e i)

def reserve : Table U K :=
  {P.tile e q L with legal := P.sealedSet e, fee := cost (P.toll q ∘ e)}

def parts (g : U → I) : Table.Tables g K :=
  fun j => P.reserve (fun i : Part g j => e i.val) q L

omit [Fintype I] in
theorem sealed_cut (g : U → I) (a : ∀ i j, e j = P.mate (e i) → g i = g j)
    (J : Finset U) : P.sealedSet e J ↔ ∀ j, (P.parts e q L g j).legal (cut g j J) := by
  constructor
  · intro b j i h
    obtain ⟨k,p,t⟩ := b i.val ((mem_cut g).mp h)
    exact ⟨⟨k,(a _ _ t).symm.trans i.property⟩,(mem_cut g).mpr p,t⟩
  intro b i h
  obtain ⟨k,p,t⟩ := b (g i) ⟨i,rfl⟩ ((mem_cut g).mpr h)
  exact ⟨k.val,(mem_cut g).mp p,t⟩

theorem combine (g : U → I) (a : ∀ i j, e j = P.mate (e i) → g i = g j)
    (l : LocalTo g (L.submatrix e e)) (u : IsUnit (L.submatrix e e).det)
    {B : Matrix V V K} (b : B.submatrix e e =
      exterior g (L.submatrix e e) (P.mat.submatrix e e)) :
    (Table.join g (P.parts e q L g)).act (slide (B.submatrix e e)) = P.reserve e q L := by
  have x : (Table.join g (P.parts e q L g)).legal = P.sealedSet e :=
    funext fun J => propext (P.sealed_cut e q L g a J).symm
  have y : (Table.join g (P.parts e q L g)).fee = cost (P.toll q ∘ e) :=
    funext ({P with pay := P.toll q}.join_pay e q L g)
  have z := congrArg Table.map (P.join_tile e q L g a l u b)
  change Table.mk _ _ _ _ = _
  rw [x,y]
  exact congrArg (Table.mk (P.sealedSet e) (cost (P.toll q ∘ e)) (q ∘ e)) z

variable {P e q L} {C : V → Prop}

theorem reserve_eq (s : Span C e) (a : ∀ i, C i → P.mate i ≠ i) (q : V → ℤ)
    (L : Matrix V V K) : P.reserve e q L = P.tile e q L := by
  have h : P.toll q ∘ e = P.pay ∘ e := funext fun i => if_neg (a _ (s.mem i))
  have y : P.sealedSet e = P.paired e := by
    ext J
    constructor
    · intro t i p
      obtain ⟨j,b,c⟩ := t i p
      exact ⟨j,b,c,fun u => a _ (s.mem i) (c.symm.trans (congrArg e u.symm))⟩
    intro t i p
    obtain ⟨j,b,c,_⟩ := t i p
    exact ⟨j,b,c⟩
  rw [reserve,h,y]; rfl

end Input
end
end FastLDMI.Arbor

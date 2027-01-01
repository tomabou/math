import FastLDMI.Tier.Traverse.Walk

/-!
# Characterization of the stopping partition

Every marked component has an exposed fork which crosses the cutoff.
Unmarked components contain no directory entries, even below their
current roots. With no cutoff, the entire account is discharged.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Traverse
open Polar Arbor Unroll Inventory Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}

variable {x y : State V K} {t : Policy} {z : View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}

def Large (t : Policy) (x : State V K) (h : V) :=
  x.m h = h ∧ t.threshold ≤ size (x.part h) ∧ ∃ l f B c, x.nodes h = .fork l f B c

def boundary (t : Policy) (x : State V K) : Finset V := by
  classical exact univ.filter (Large t x)

omit [Field K] [DecidableEq V] in
@[simp] theorem mem_boundary : h ∈ boundary t x ↔ Large t x h := by
  simp [boundary]

omit [DecidableEq V] [Field K] in
theorem Stop.cross (w : Stop t x) (g : h ∈ boundary t x)
    (v : x.nodes h = .fork l f B c) :
    ∃ r, t.limit = some r ∧ r < x.depth h+l := by
  obtain ⟨e,j,_⟩ := mem_boundary.mp g
  have n : ¬t.within (x.depth h+l) := fun z => w h l f B c ⟨e,v,fun _ => z⟩
  unfold Policy.within at n
  push Not at n
  exact n

theorem Stop.large (w : Stop t x) (s : x.m h = h)
    (u : x.nodes h = .fork l f B c) : t.threshold ≤ size (x.part h) := by
  by_contra a
  exact w h l f B c ⟨s,u,fun p => (a p).elim⟩

theorem Stop.full (w : Stop t x) (e : t.limit = none) :
    boundary t x = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i m
  obtain ⟨l,f,B,c,v⟩ := (mem_boundary.mp m).2.2
  obtain ⟨s,k,_⟩ := w.cross m v
  rw [e] at k; contradiction

namespace Valid
variable (w : Valid t x a b)
include w

theorem local_empty (m : x.m i ∉ boundary t x) :
    ∀ j, x.part (x.m i) j → x.bank.owner j = none := by
  by_cases e : size (x.part (x.m i)) < t.threshold
  · exact w.small e
  obtain ⟨_,_,a⟩ := w.real i
  have u : ∀ l f B c, x.nodes (x.m i) ≠ .fork l f B c :=
    fun l f B c p => m (mem_boundary.mpr ⟨w.fixed i,le_of_not_gt e,l,f,B,c,p⟩)
  generalize x.nodes (x.m i) = y at a u
  cases a with
  | point z _ | pair z _ => exact z.openAt
  | fork | held => exact (u _ _ _ _ rfl).elim

theorem full_empty (z : Stop t x) (e : t.limit = none) :
    ∀ i, x.bank.owner i = none := by
  intro i
  exact w.local_empty (i:=i) (by rw [z.full e]; simp) i rfl

theorem full_paid (z : Stop t x) (e : t.limit = none) : a = 0 ∧ b = 0 :=
  w.budget.empty fun i _ => w.full_empty z e i

end Valid

def arrange (t : Policy) (x : State V K) (j : V → V) (H : Matrix V V K) :
    Batch.Deck V K := ⟨x.m,boundary t x,x.nodes,fun _ => x.bank,x.q,j,H⟩

theorem Valid.ready (w : Valid t x a b) (j : V → V) (H : Matrix V V K)
    (u : ∀ h ∈ boundary t x, x.part h (j h)) :
    Inventory.Ready t.threshold (arrange t x j H) x.bank := by
  refine ⟨?_,fun _ => Batch.SameBank.refl _ _,?_,fun _ g => (mem_boundary.mp g).2.1,u⟩
  · intro i j e
    obtain ⟨_,_,p⟩ := w.real i
    exact ((p.inside (i:=i) rfl e) : x.m j = x.m i).symm
  intro h g
  obtain ⟨e,k,l,f,B,c,y⟩ := mem_boundary.mp g
  obtain ⟨P,M,m⟩ := w.stored e
  exact ⟨P,M,l,f,B,c,m,y⟩

theorem boundary_le (t : Policy) (x : State V K) :
    t.threshold * (boundary t x).card ≤ Fintype.card V := by
  exact Inventory.count (x:=arrange t x x.m 0) fun _ h => (mem_boundary.mp h).2.1


end
end FastLDMI.Tier.Traverse

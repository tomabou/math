import FastLDMI.Window.Conform.Install

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Foil
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m d : V → V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K}
def inside (C : Finset V) (B : Matrix V V K) :=
  Matrix.of fun i j => if i ∈ C ∧ j ∈ C then B i j else 0

def strip (C : Finset V) (f : V → K) := fun i => if i ∈ C then f i else 0

section
omit [Fintype V]

theorem inside_get (p : i ∈ C) (r : j ∈ C) (B : Matrix V V K) :
    inside C B i j = B i j := if_pos ⟨p,r⟩

theorem inside_scope (a : inside C B i j ≠ 0) : i ∈ C ∧ j ∈ C := by
  by_contra t
  exact a (if_neg t)

theorem inside_aligned (r : ∀ i ∈ C, m i = h) (B : Matrix V V K) :
    Aligned m (inside C B) := by
  intro i j e
  rw [r i (inside_scope e).1,r j (inside_scope e).2]

theorem inside_zero (p : i ∉ C) (B : Matrix V V K) (j : V) :
    inside C B i j = 0 := if_neg fun v => p v.1

theorem strip_get (p : i ∈ C) (f : V → K) : strip C f i = f i := if_pos p

theorem supported (i : V) (a : strip C f i ≠ 0) : i ∈ C := by
  by_contra t; exact a (if_neg t)

theorem inside_alt (u : Cache P Y (· ∈ C) o M) : Alt (inside C o.B) := by
  constructor
  · intro i
    by_cases p : i ∈ C
    · rw [inside_get p p,u.diag i p]
    rw [inside_zero p]
  intro i j
  by_cases p : i ∈ C ∧ j ∈ C
  · rw [inside_get p.1 p.2,inside_get p.2 p.1,u.skew i j p.1 p.2]
  simp [inside,p,mt And.symm p]

theorem frame (u : Cache P Y (· ∈ C) o M) (s : Crown.Major C o.m H) :
    Rack.Frame C (C \ H) (inside C o.B) := by
  intro i j n
  obtain ⟨p,r⟩ := inside_scope n
  rw [inside_get p r] at n
  exact ⟨p,r,s.crosses p r (u.border i j p r n)⟩

end

structure Plate (V K : Type) where
  m : V → V
  q : V → ℤ
  nodes : V → Twig V K

def plate (x : Store V K) : Plate V K := ⟨x.m,x.q,x.nodes⟩

def Plate.atB (p : Plate V K) (B : Matrix V V K) : Store V K :=
  ⟨⟨p.m,p.q,B⟩,p.nodes⟩

def splitAt (p : Plate V K) (C : Finset V) (o : Store V K) : Plate V K :=
  ⟨fun i => if i ∈ C then o.m i else p.m i,
   fun i => if i ∈ C then o.q i else p.q i,
   fun i => if i ∈ C then o.nodes i else p.nodes i⟩

def snapshot (p : Plate V K) (C : Finset V) (X : Matrix V V K) : Store V K :=
  p.atB (inside C X)

def joinAt (p : Plate V K) (C : Finset V) (k : V) (l : ℤ) (g : V → K)
    (X : Matrix V V K) : Plate V K :=
  ⟨fun i => if i ∈ C then k else p.m i,
   fun i => if i ∈ C then grow p.q k l i else p.q i,
   fun i => if i = k then .fork l g (p.atB X).toBed p.nodes else p.nodes i⟩

end Foil

end
end FastLDMI.Gliding

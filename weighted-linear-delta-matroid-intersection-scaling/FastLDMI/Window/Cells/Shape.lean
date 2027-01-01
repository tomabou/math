import FastLDMI.Window.Cells.Budget

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Cells
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
open Recode
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K] {v : Axis V}
  {C D H : Finset V} {m : V → V} {h i j : V}
  {P : Arbor.Input V K} {x y : Store V K} {a : V → Twig V K}
  {L M A B R J : Matrix V V K} {b : Bed V K} {t : Twig V K}
  {k n N : ℕ} {f : V → K} {l : ℤ} {q : V → ℤ}


variable {p : Block V K}

theorem surface (v : Axis V) (s : Surface P (· ∈ C) b L) :
    Surface P (· ∈ C) (freshBed v C b) L := by
  refine ⟨s.fixed,s.faces,s.block,?_,?_⟩
  · intro i j h k z
    exact s.price _ _ h k (by rw [←cross_on v s h k];exact z)
  intro E _ _ e t
  exact Eq.trans (Matrix.ext fun i j => cross_on v s (t.mem i) (t.mem j)) (s.contact t)

theorem branch (v : Axis V) (s : Arbor.Branch P (· ∈ C) h q L l f b M) :
    Arbor.Branch P (· ∈ C) h q L l f (freshBed v C b) M :=
  ⟨surface v s.low,s.positive,s.center,s.split,s.ordinary,s.parity,s.ready,s.prices,
    s.map,s.base,s.top⟩

structure Cell (P : Input V K) (C : Finset V) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (n : ℕ) (t : Twig V K) : Prop where
  real : Arbor.Real P (· ∈ C) h q L t
  clip : Tier.Clipped n .empty (· ∈ C) h t

def ValidKids (P : Input V K) (C : Finset V) (m : V → V) (q : V → ℤ)
    (L : Matrix V V K) (n : ℕ) (p : Block V K) :=
  ∀ h ∈ hubs C m, Cell P (area C m h) h q L n (p (area C m h) h).value

theorem child_here (v : Axis V) (z : Partition C m) (g : ValidKids P C m q L n p)
    (h : i ∈ C) :
    Arbor.Real P (region (· ∈ C) m (m i)) (m i) q L ((tree v C m p).value (m i)) ∧
    Tier.Clipped n .empty (region (· ∈ C) m (m i)) (m i) ((tree v C m p).value (m i)) := by
  rw [tree_at v p (z _ h),←same_area]
  exact ⟨(g _ (z _ h)).real,(g _ (z _ h)).clip⟩

theorem layer_ok (v : Axis V) (s : Arbor.Branch P (· ∈ C) h q L l f b M)
    (row : Tier.Inventory.size (· ∈ C) < n → Tier.ShortRow (· ∈ C) h l f b.q)
    (g : ValidKids P C b.m b.q M n p) :
    Cell P C h q L n (layer v C l f b p).value := by
  rw [layer_val]
  exact ⟨.fork (branch v s) (fun _ r => (child_here v (roots s.low) g r).1),
    .fork (fun k => by cases (show none = some h from k _ s.center)) row
      (fun _ r => (child_here v (roots s.low) g r).2)⟩

def point (V K : Type) : Result (Twig V K) :=
  ⟨.point,steps [.read,.read,.jump,.read,.jump,.write]⟩

def node (v : Axis V) : ℕ → Finset V → Twig V K → Result (Twig V K)
  | 0,_,_ => point V K
  | _+1,_,.point => point V K
  | _+1,C,.pair R J => onPair v C R J
  | k+1,C,.fork l f b a =>
    layer v C l f b (fun D i => node v k D (a i))

end Cells

end
end FastLDMI.Gliding

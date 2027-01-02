import NR15.Wade.Map
import NR15.Crag.Protect
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Wade

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge NR53.Wedge.Spin.Crop
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Crag
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)
variable {F : Type} [Field F] [DecidableEq F] {n m a b k l t : ℕ}
  {e : Fin m ↪ Fin n} {i j z : Fin m}
  {p p' q q' : Pile F} {x y : Cabinet F} {r : Fin n → Fin n} {s : Fin m → Fin m}
  {A N : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {D : Plate F n} {E : Plate F m} {L G : Set (Fin m)}
  {u v : Fin n → Fin n → F} {u' v' : Fin m → Fin m → F}
  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}

structure Passage (e : Fin m ↪ Fin n) (x y : Cabinet F) (A B : Matrix (Fin n) (Fin n) F)
    (C : Matrix (Fin m) (Fin m) F) (Z : Set (Fin n)) : Prop where
  start : ∃ r, Twig.Archive x r A
  stop : ∃ s, Twig.Archive y s C
  stable : Stable x A B Z

theorem Passage.corresponds {σ : Fin n → Fin m} {Z : Set (Fin n)}
    (u : Passage e x y A N B Z) (g : Match e x y a b j)
    (m : (e j,a) ∈ nodes n x) (v : 3 < a) (q : ∀ i, σ (e i) = i)
    (s : Disjoint (Level.cell x a (e j)) Z)
    (h : ∀ i ∈ Level.cell y b j, ∀ k ∈ Level.cell y b j, N (e i) (e k) = B i k) :
    Corresponds x y σ (e j,a) (j,b) := by
  obtain ⟨_,r⟩ := u.start
  obtain ⟨_,t⟩ := u.stop
  obtain ⟨_,_,z⟩ := u.stable _ _ m v s
  rw [g.left] at z
  obtain ⟨_,_,d⟩ := arbor (t.get g.owner) (g.deep j g.owner)
  exact g.to_node m r t q z d h

end NR15.Wade

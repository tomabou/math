import NR15.Crag.Arbor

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

def Spans (e : Fin m ↪ Fin n) (a b : ℕ) := ∃ i, a = (e i).val ∧ b = i.val

theorem Spans.eq (g : Spans e (e i).val j.val) : i = j := by
  obtain ⟨k,m,y⟩ := g
  exact (e.injective (Fin.ext m)).trans (Fin.ext y.symm)

theorem Spans.fixed (g : Spans e a b) : a = (e i).val ↔ b = i.val := by
  obtain ⟨k,rfl,rfl⟩ := g
  exact ⟨fun t => congrArg Fin.val (e.injective (Fin.ext t)),fun t => congrArg (fun i => (e i).val) (Fin.ext t)⟩

structure Bridge (e : Fin m ↪ Fin n) (p q : Pile F) : Prop where
  size : p.2.1 = q.2.1
  head : ∀ k < q.2.1, Spans e (p.2.2 k).2.1 (q.2.2 k).2.1
  coeff : ∀ k < q.2.1, (p.2.2 k).2.2.1 = (q.2.2 k).2.2.1

theorem Bridge.shift (g : Bridge e p q) (s : Twig.Clone p p') (t : Twig.Clone q q') :
    Bridge e p' q' := by
  refine ⟨by rw [← s.height,g.size,t.height],?_,?_⟩
  · intro k m
    rw [← t.height] at m
    rw [← s.head k (by rw [g.size];exact m),← t.head k m]
    exact g.head k m
  intro k m
  rw [← t.height] at m
  rw [← s.coefficient k (by rw [g.size];exact m),← t.coefficient k m]
  exact g.coeff k m

theorem Bridge.earlier (g : Bridge e p q) (s : p'.Same p.pop) (t : q'.Same q.pop) :
    Bridge e p' q' := by
  have a : p'.2.1 = p.2.1-1 := s.height
  have := g.size
  have b : q'.2.1 = q.2.1-1 := t.height
  refine ⟨by rw [a,b,g.size],?_,?_⟩
  · intro k r
    rw [s.cells k (by omega),t.cells k r]
    exact g.head k (by omega)
  intro k r
  rw [s.cells k (by omega),t.cells k r]
  exact g.coeff k (by omega)

theorem Bridge.last (g : Bridge e p q) (m : 0 < q.2.1) :
    Spans e p.top.2.1 q.top.2.1 ∧ p.top.2.2.1 = q.top.2.2.1 := by
  unfold Pile.top Pile.datum
  rw [g.size]
  exact ⟨g.head _ (by omega),g.coeff _ (by omega)⟩

end NR15.Wade

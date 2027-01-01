import FastLDMI.Window.Conform.Mask
import FastLDMI.Tier.Sectional.Diagonal
import FastLDMI.Arbor.Two

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional
noncomputable section
namespace Conform
variable {V U K : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] [Field K]
  {i j h k : V} {a b : U} {l t : ℤ} {p q r : V → ℤ} {f g : V → K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {C D : V → Prop} {m d : V → V} {e : U → V} {x y : Store V K}

/-- A cut just above one ordinary fork, and its state immediately
below. The reconstructed contact is masked after the row operation. -/
structure Seam (C : V → Prop) (h : V) (l : ℤ) (f : V → K) (x z : Store V K) : Prop where
  left : C h
  label : ∀ i, C i ↔ x.m i = h
  names : ∀ i, ¬ C i → x.m i = z.m i
  nodes : ∀ i, ¬ C i → x.nodes i = z.nodes i
  price : ∀ i, ¬ C i → x.q i = z.q i
  shifted : Arbor.Shift C h z.q x.q l
  closed : Closed z.m C
  fixed : ∀ i, z.m (z.m i) = z.m i
  mask : x.B = remainder x.m (Table.inBasis (fan h f) z.B)

variable {z w : Store V K}

namespace Seam
variable (u : Seam C h l f x z)
include u

theorem root (p : C i) : x.m i = h := (u.label i).mp p

theorem area (p : C i) : clan x.m i = C := by
  ext j; unfold clan
  rw [u.root p]; exact (u.label _).symm

theorem sealed : Closed x.m C := fun i j t => by rw [u.label,u.label,t]

theorem aligned : Merges z.m x.m := by
  intro i j h'
  by_cases p : C i
  · rw [u.root p,u.root ((u.closed h').mp p)]
  rw [u.names _ p,u.names _ (mt (u.closed h').mpr p),h']

theorem outside (p : ¬ C i) : ¬ C (z.m i) :=
  mt (u.closed (u.fixed i)).mp p

theorem classes (p : ¬ C i) : clan x.m i = clan z.m i := by
  ext j; unfold clan
  exact ⟨fun v => by rw [← u.names _ p,← u.names _ (mt (u.sealed v).mp p),v],
    fun v => u.aligned v⟩

theorem root_out (p : ¬ C i) : x.nodes (x.m i) = z.nodes (z.m i) := by
  rw [u.names i p,u.nodes _ (u.outside p)]

theorem stable (i : V) : x.m (x.m i) = x.m i := by
  by_cases p : C i
  · rw [u.root p,u.root u.left]
  rw [u.names _ p,u.names _ (u.outside p),u.fixed]

theorem label_iff (v : Seam C k l g y w) (a : Mirror P Y z w A)
    (i j : V) : x.m i = x.m j ↔ y.m i = y.m j := by
  by_cases p : C j
  · rw [u.root p,v.root p,←u.label,←v.label]
  change clan x.m j i ↔ clan y.m j i
  rw [u.classes p,v.classes p,a.clans]

theorem parity (v : Seam C k l g y w) (a : Mirror P Y z w A)
    (i : V) : x.q i % 2 = y.q i % 2 := by
  have r := a.parity i
  by_cases p : C i
  · rw [u.shifted _ p,v.shifted _ p]
    split <;> split <;> omega
  rw [u.price _ p,v.price _ p,r]

end Seam

end Conform

end
end FastLDMI.Gliding

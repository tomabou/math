import FastLDMI.TS2.Border.Price
import FastLDMI.TS2.Launch.Run

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Border

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {J : Finset V}
    {B Q : Matrix V V K} {f r z : V → K} {u : K}

open Launch Gauge Activation Current Recursive
variable {m : ℕ} {S : Chart (Nodes m) (Fin m) K}
    {α g : Labels m → K} {D : Finset (Fin m)} {G A : PairTable m K}

variable {x : Recursive.Result m K} {w : Fin m → ℕ}
    {L : Matrix (Space m) (Space m) K} {y : Store (Space m) K} {c : ℤ}

structure Reached (A : PairTable m K) (w : Fin m → ℕ) (α : Labels m → K)
    (x : Recursive.Result m K) (y : Store (Space m) K)
    (L : Matrix (Space m) (Space m) K) (c : ℤ) : Prop where
  valid : Valid A w x
  legal : Legal A
  final : Final (signal x α) (main m) y L c
  room : ∀ D, bill x.face.chart D < c

def row (x : Recursive.Result m K) (L : Matrix (Space m) (Space m) K)
    (g : Labels m → K) : Space m → K := pull L (testRow x g)

theorem attained (v : Valid A w x) (n : Legal A) (p : Launch.Cert x.face.chart (x.gauge *ᵥ α) y) :
    ∃ L c, Reached A w α x y L c := by
  obtain ⟨L,c,h,b⟩ := p
  exact ⟨L,c,v,n,h,fun D => b _ ((Arbor.paired _ _).mpr ⟨D,rfl⟩)⟩

namespace Reached
variable (p : Reached A w α x y L c)
include p

theorem packet (g : Labels m → K) :
    Packet (signal x α) (main m) (side m) (testRow x g) :=
  Launch.packet p.valid.alt _ _

theorem honest : Global.Finder.Honest (signal x α) :=
  Border.honest p.valid p.legal _

theorem lower {k : ℤ} (b : Best A x.face.chart α g k) (h : k ≤ c) :
    Floor y.q (row x L g) (k + y.q (main m)) :=
  p.final.priced (p.packet g) (paid p.valid b) h

theorem mark {k : ℤ} (b : Best A x.face.chart α g k) (h : k ≤ c) :
    (∃ D : Finset (Fin m), KernelTest A (D.disjSum D) α g ∧ bill x.face.chart D = k) ↔
      Mark y.m (tight y.q y.B) (main m) (side m)
        (keep y.q (k + y.q (main m)) (row x L g)) := by
  have o := (p.packet g).mark p.final.forest (p.lower b h)
  rw [add_sub_cancel_right] at o
  refine Iff.trans ?_ o
  constructor
  · rintro ⟨D,t,e⟩
    exact ⟨_,(translate_test p.valid _ _ _).mpr t,e⟩
  rintro ⟨J,t,e⟩
  obtain ⟨D,rfl⟩ := (Arbor.paired x.face.chart J).mp t.1
  exact ⟨D,(translate_test p.valid _ _ _).mp t,e⟩

theorem priority {D E : Finset (Fin m)} (h : bill x.face.chart D ≤ bill x.face.chart E) :
    ∑ j ∈ E, w j ≤ ∑ j ∈ D, w j := by
  by_contra! n
  have e := p.valid.signed D E n
  rw [bill,bill,pair_fee,pair_fee] at h
  omega

end Reached

end Border

end
end FastLDMI.TS2

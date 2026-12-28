import GMP.Local.Band

/-!
# Locating a nonzero original coefficient in the reader band
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

theorem reach_input (hi : h.family.keep k i) (live : h.Carrier C) (kill : h.Killed C)
    (m : h.WitnessArea i Q x) (on : C x ≠ 0) (active : ¬h.isTip x) :
    ∃ y, h.WitnessArea i Q y ∧ h.major y ∧ C y ≠ 0 := by
  by_contra none
  have push (y) (mem : h.WitnessArea i Q y) (nz : C y ≠ 0) (nt : ¬h.isTip y) :
      ∃ e ∈ t.dummy, y = e.2 := by
    rcases live y nz with v|⟨e,me,l|r⟩
    · exact (none ⟨y,mem,v,nz⟩).elim
    · exact (nt ⟨e,me,l⟩).elim
    exact ⟨e,me,r⟩
  obtain ⟨e,me,rfl⟩ := push x m on active
  obtain ⟨ps,log⟩ := h.log
  have bi := (history_core _ h.ok).bi
  refine no_dummy_cycle bi log (fun u => C u.2 ≠ 0 ∧ h.WitnessArea i Q u.2) ?_ me ⟨on,m⟩
  rintro u mu ⟨nz,here⟩
  have vanish : ∑ x, Physical.bit t.A u.1 x * C x = 0 := kill _ mu
  have next : ∃ x, x ≠ u.2 ∧ Physical.bit t.A u.1 x * C x ≠ 0 := by
    by_contra no
    push Not at no
    rw [sum_eq_single_of_mem u.2 (mem_univ _) (fun x _ diff => no x diff),
      Pf.bit_one (h.walls.own _ mu),one_mul] at vanish
    exact nz vanish
  obtain ⟨y,diff,hit⟩ := next
  obtain ⟨edge,v⟩ := mul_ne_zero_iff.mp hit
  have adj : Adj t.A u.1 y := Physical.bit_ne.mp edge
  have mem := h.area_next hi mu here diff adj
  have free : ¬h.isTip y := fun ⟨w,mw,q⟩ => h.walls.separate _ mu _ mw (q ▸ adj)
  obtain ⟨w,mw,rfl⟩ := push y mem v free
  exact ⟨w,mw,⟨v,mem⟩,diff,adj⟩

structure Readable (i : ℕ) (Q : UMP.Selection m) (y : Node n m) : Prop where
  seat : ∃ j, h.Seat i Q j ∧ h.ReaderBand j Q y
  real : h.major y
  one : h.weight i Q y ≠ 0

theorem read_exists (lit : h.Illuminated Q) (hi : h.family.keep k i)
    (used : h.used Q i) (seat : h.Seat i Q j) :
    ∃ y, h.ReaderBand j Q y ∧ h.majorPart (h.weight i Q) y = 1 := by
  obtain ⟨x,vis⟩ := lit.exits i hi used
  obtain ⟨nz,nt⟩ := h.visible_iff.mp vis
  obtain ⟨eq,_,on⟩ := h.projection nz
  have pos : h.WitnessArea j Q x := .inl ⟨seat.direct hi vis,eq.trans seat.same.symm⟩
  obtain ⟨y,a,real,v⟩ := h.reach_input seat.keep (h.carrier_weight i Q) (h.kill_weight hi Q) pos on nt
  exact ⟨y,h.reader_area a,by rw [majorPart,ite_eq_left real,Pf.nonzero _ v]⟩

theorem from_band (seat : h.Seat i Q j) (band : h.ReaderBand j Q y)
    (one : h.majorPart (h.weight i Q) y = 1) : h.Readable i Q y := by
  rw [majorPart] at one
  split at one
  · exact ⟨⟨j,seat,band⟩,by assumption,one.trans_ne one_ne_zero⟩
  exact (zero_ne_one one).elim

end GMP.Panels.FrozenChart

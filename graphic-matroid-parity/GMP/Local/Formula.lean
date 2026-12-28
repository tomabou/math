import GMP.Local.Packet

/-!
# The two-coordinate statement on the actual frozen table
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

variable {L : SignalSpace n m} {R : Focus n m}

theorem packet_keys (hi : h.family.keep k i) (lit : h.Lit Q)
    (anchor : (h.visible i Q).coeff x ≠ 0) (allow : h.allowed i (h.target i Q) x z)
    (high : h.target i Q < h.level z) (set : h.Packet i z L)
    (read : h.Readable i Q y) (meet : h.Junction i x z j)
    (factor : h.Factor j Q (h.level z) R) :
    h.TwoKeys i Q (h.level z) y R L := by
  have e := h.ending hi lit anchor allow meet
  refine ⟨hi,high,read,j,e.keep,e.sub,factor,fun v nz => ⟨set.aligned v nz,?_⟩⟩
  have mem : v ∈ h.members j := by
    by_cases rev : h.members i ⊆ h.members j
    · exact rev (set.present v nz)
    exact (set.common j e.keep ⟨e.sub,rev⟩ v nz).mpr e.mz
  refine ⟨e.keep,e.sub,mem,e.busy,e.same,?_⟩
  intro u mu used inside
  obtain ⟨hu,sub,_⟩ := h.mem_children.mp mu
  have strict : h.members u ⊂ h.members i :=
    ⟨sub.1.trans e.sub,fun no => sub.2 (e.sub.trans no)⟩
  exact e.stop _ mu used ((set.common u hu strict v nz).mp inside)

theorem readable_exists (hi : h.family.keep k i) (lit : h.Illuminated Q) (used : h.used Q i) :
    ∃ y, h.Readable i Q y := by
  obtain ⟨u,seat⟩ := h.find_seat hi used
  obtain ⟨y,band,nz⟩ := h.read_exists lit hi used seat
  exact ⟨y,h.from_band seat band nz⟩

theorem two_coordinates (run : Change.Lineage G.matrix s t h.code)
    (hi : h.family.keep k i) (lit : h.Illuminated Q)
    (anchor : (h.visible i Q).coeff x ≠ 0) (allow : h.allowed i (h.target i Q) x z)
    (high : h.target i Q < h.level z) (set : h.Packet i z L) :
    ∃ E, h.Within i Q E ∧ (univ.filter fun x => E x ≠ 0).card ≤ 2 ∧
      ∀ C, h.Legal i Q (h.level z) C →
        E ⬝ᵥ h.majorPart C = h.coefficients L ⬝ᵥ h.K0 *ᵥ h.majorPart C := by
  obtain ⟨nz,nt⟩ := h.visible_iff.mp anchor
  obtain ⟨y,read⟩ := h.readable_exists hi lit (h.occupied hi nz nt)
  obtain ⟨j,meet⟩ := h.junction_exists hi ((h.visible i Q).located x anchor) set.here
  obtain ⟨R,factor⟩ := h.factor_exists lit j (h.level z)
  have keys := h.packet_keys hi lit.lit anchor allow high set read meet factor
  exact ⟨_,keys.within (h.coefficients L),keys.two _,fun _ v => keys.equation run lit v⟩

end GMP.Panels.FrozenChart

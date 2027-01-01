import FastLDMI.Frontier.Tests

/-!
# The V1–V2 fullness guarantee

Recovering tests on all equality layers ensures that a nested
pending part offers exactly the required full star, independently
of its temporary hub and positive length.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {S : Table V K} {A : Change V K} {P : Rep V K} {J : Finset V}
    {a b h : V} {L W B : Matrix V V K} {p q : V → ℤ} {l : ℤ}

namespace Packet

variable {B : Packet V K}

def read (B : Packet V K) (p : V → ℤ) := lead (B.source p) (B.source p) B.linear

theorem Valid.test (v : B.Valid p) (P : Rep V K) (r : V → K) :
    Tests (B.exactMap p * P) B.hub r ↔ Tests P B.initial (r ᵥ* B.read p) :=
  route_test v.basis.leading.unit _ _ _ _

theorem Valid.nonzero (v : B.Valid p) {r : V → K} (nz : r ≠ 0) :
    r ᵥ* B.read p ≠ 0 := by
  intro e
  apply nz
  have h : IsUnit (B.read p) := (isUnit_iff_isUnit_det _).mpr v.basis.leading.unit
  exact vecMul_injective_of_isUnit h (e.trans (zero_vecMul _).symm)

theorem Valid.good (v : B.Valid S.q) (ok : S.Ordinary)
    (complete : ∀ r : V → K, r ≠ 0 → ∃ R, S.offers R ∧ Tests R B.initial r)
    (pos : 0 < l) : ((B.apply S).rise B.hub l).Good B.hub := by
  apply (v.ordinary ok).create pos
  intro r nz
  obtain ⟨R,⟨J,j,e⟩,w⟩ := complete _ (v.nonzero nz)
  exact ⟨_,⟨J,j,v.exact e⟩,(v.test R r).mpr w⟩

theorem Valid.preserve (v : B.Valid S.q) (ok : S.Ordinary)
    (old : (S.rise B.initial l).Good B.initial) (pos : 0 < l)
    {len : ℤ} (p : 0 < len) : ((B.apply S).rise B.hub len).Good B.hub := by
  apply v.good ok _ p
  intro r nz
  obtain ⟨P,⟨J,j,e⟩,t⟩ := old.full.tests _ nz
  obtain ⟨R,_,w,_,b⟩ := ok.down j pos e
  exact ⟨R,⟨J,j,w⟩,(b r).mpr t⟩

end Packet
end
end FastLDMI.Polar.Frontier

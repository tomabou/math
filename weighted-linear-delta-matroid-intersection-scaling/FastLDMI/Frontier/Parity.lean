import FastLDMI.Frontier.Packet

/-!
# Evenness after two singleton coordinate turns

At the intermediate plane the maximum cardinality can be odd. Its
value is unchanged by the vertical linear and shear factors. Applying
the second singleton turn restores evenness without preserving the
original horizontal-coordinate count.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {S : Table V K} {A : Change V K} {P : Rep V K} {J : Finset V}
    {a b h : V} {L W B : Matrix V V K} {p q : V → ℤ} {l : ℤ}

theorem pair_parity (a b : V) (c : Preserves (fun _ => 1) (fun _ => 1) A)
    (g : Plane P) (e : Even P) :
    Even (turn K {b} * (A * (turn K {a} * P))) := by
  have odd := (turn_iso K {a}).map g
  obtain ⟨J,w⟩ := odd.peak (fun _ => 1)
  obtain ⟨D,z⟩ := (c.toIso.map odd).peak (fun _ => 1)
  have le := (w.bound.map odd c) D z.showAt
  have ge := (c.under_iff odd).mp z.bound J w.showAt
  rw [count_score,count_score] at le ge
  have par := e _ ((turn_shows ..).mp w.showAt)
  have cj := symm_count J {a}
  intro F h
  have rel := z.showAt.parity (c.toIso.map odd) ((turn_shows ..).mp h)
  have cf := symm_count F {b}
  have cp := symm_count D (F ∆ {b})
  rw [card_singleton] at cf cj
  omega

theorem Packet.Valid.ordinary {B : Packet V K} (v : B.Valid S.q) (ok : S.Ordinary) :
    (B.apply S).Ordinary := by
  refine ⟨v.safe ok.toSafe,fun {J} j => ?_⟩
  rw [Packet.state,Packet.change,Matrix.mul_assoc,Matrix.mul_assoc]
  exact pair_parity _ _ ((slide_count v.alt).mul (basis_count v.basis.unit))
    (ok.plane J) (ok.even j)

end
end FastLDMI.Polar.Frontier

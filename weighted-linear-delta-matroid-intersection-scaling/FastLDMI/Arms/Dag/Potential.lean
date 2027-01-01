import FastLDMI.Arms.Dag.Report

/-! # Charge each report to a lost color or a retired private position -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J R : Finset I} {i j k a b c : I} {φ ψ : I → I}
    {M : I → Symbol I K} {ρ : I → K} {P Q : Script I K}

def potential (A L : Finset I) (φ : I → I) := (roots A φ).card + L.card

omit [Fintype I] in
theorem potential_init (A L : Finset I) : potential A L id = A.card + L.card := by
  simp [potential,roots]

omit [Fintype I] in
theorem potential_pos {D : I → Col I K} (p : Paint D A L φ) (m : A.Nonempty) :
    A.card < potential A L φ := by
  have h := card_le_card p.sub
  obtain ⟨i,v⟩ := m
  have y := card_pos.mpr (show (roots A φ).Nonempty from ⟨_,p.fixed i v⟩)
  unfold potential;omega

set_option maxHeartbeats 800000 in
theorem Probe.cost (v : Probe M A L φ i j J ψ P)
    (p : Paint (view M 0) A L φ) (d : Direct M) :
    P.count + potential A J ψ ≤ potential A L φ ∧
      P.size + 16*potential A J ψ ≤ 16*potential A L φ + 12 := by
  cases v with
  | gone | none | same => simp [Script.count,Script.size];omega
  | left k _ _ =>
    have y := card_pos.mpr (show L.Nonempty from ⟨_,k⟩)
    simp only [Script.count,Script.size,Term.size,d _,potential,card_erase_of_mem k]
    omega
  | right k _ _ =>
    have y := card_pos.mpr (show L.Nonempty from ⟨_,k⟩)
    simp only [Script.count,Script.size,Term.size,d _,potential,card_erase_of_mem k]
    omega
  | @merge g a h b J w k P n m y q e =>
    have u := p.root (p.fixed _ n)
    have z := p.root (p.fixed _ m)
    have a₁ := q.matchup p u z (color_apart A y)
    have cost := e.space d a₁
    have o := q.restore p u z (color_apart A y) (e.safe 0)
    obtain ⟨l,b₁,r⟩ := o.silence P.silent_zero
    have h := root_cost (p.trim l.sub b₁) r.root (p.fixed _ n) (p.fixed _ m)
      (r.left u.mem) (r.right z.mem) y
    unfold Budget at cost
    rw [q.fresh_eq,d _,Term.size] at cost
    simp only [restoreBoth,Script.count,Script.size,potential]
    omega

end FastLDMI.Arms.Dag

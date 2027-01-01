import FastLDMI.Gate.Inner.Total
import FastLDMI.TS2.Strip.Main

/-! # Strip bank recursion terminates for every family of requested supports -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Gate.Inner
open Polar Arms TS2
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3200
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B : Matrix V V K} {d : Axis V} {X : Site V K}
  {f : V → K} {k m n N : ℕ}

open Strip
variable [Fintype I] [DecidableEq I] [DecidableEq K]
  {p : Strip.Rig I V} {U : I → Finset V} {s : Finset V}

theorem stem {P : List (Site V K)}
    (sub : ∀ X ∈ P, Returns (procedure p h B U) X.zone) :
    ∃ L t, Stem p h B U P L t := by
  induction P with
  | nil => exact ⟨_,_,.nil⟩
  | cons X P ih =>
    obtain ⟨_,_,a⟩ := sub X (.head _)
    obtain ⟨_,_,b⟩ := ih (fun Y e => sub Y (.tail _ e))
    exact ⟨_,_,.cons a b⟩

/-- The finite control tree of `Mesh` only needs a clean current zone and
a depth bound for the splitter. No signal validity or cost bound is needed. -/
theorem mesh (p : Strip.Rig I V) (U : I → Finset V) (a : Clean h B s)
    (d : s.card ≤ 2^p.l) : Returns (procedure p h B U) s := by
  suffices go : ∀ k, ∀ r : Finset V, Clean h B r → r.card ≤ 2^p.l → r.card ≤ 2^k →
      Returns (procedure p h B U) r from go p.l s a d d
  intro k
  induction k with
  | zero =>
    intro r c _ b
    rw [pow_zero] at b
    have e := c.whole.even c.binary
    rw [card_eq_zero.mp (show r.card = 0 by omega)]
    exact ⟨_,_,Mesh.empty⟩
  | succ k ih =>
    intro r c e b
    by_cases g : 2 < r.card
    · obtain ⟨P,m,u,v,_⟩ := DNS.fresh p.u c e
      have sub : ∀ X ∈ P, Returns (procedure p h B U) X.zone := by
        intro X j
        obtain ⟨x,y,_⟩ := v.march.member j
        have l := v.small g j
        rw [pow_succ] at b
        exact ih X.zone (c.restrict y x.whole) ((card_le_card y).trans e) (by omega)
      obtain ⟨_,_,z⟩ := stem sub
      exact ⟨_,_,Mesh.branch g u z⟩
    have f := c.whole.even c.binary
    by_cases r0 : r.card = 0
    · rw [card_eq_zero.mp r0]
      exact ⟨_,_,Mesh.empty⟩
    exact tiny_run p h B U (show r.card = 2 by omega)

theorem solve (p : Strip.Rig I V) (z : p.n ≤ 2^p.l) (c : Clean h B univ)
    (U : I → Finset V) : Returns (procedure p h B U) univ :=
  mesh p U c ((card_le_univ _).trans ((Strip.dimension p.α).le.trans z))

end
end FastLDMI.Gate.Inner

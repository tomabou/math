import GMP.Common.Direct
import GMP.Panels.CodeForest

/-!
# A unique outgoing name at each positive shell

The name is fixed by the transfer at the split pair and does not
depend on the height or on the current bag.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

def Passage (r : ℕ → Node n m) :=
  ∀ i, h.family.keep k i → ∀ x, h.exposedHere i x →
    ∀ j, (h.code x).2 = some j → ∀ y, (h.code y).1 = some j →
      (h.exposedHere i y ∧ h.level y = h.level x) ∨
        (r i = j ∧ h.base i + h.level x = h.day i)

/-- Complementary levels and a common second endpoint for all departing edges. -/
theorem passage (run : Change.Lineage G.matrix s t h.code) : ∃ r, h.Passage r := by
  obtain ⟨F,tag⟩ := Charted.tagged run
  refine ⟨fun i => F (h.tip i,h.bud i),?_⟩
  intro i hi x mx j tail y head
  by_cases special : F (h.tip i,h.bud i) = j ∧ h.base i + h.level x = h.day i
  · exact .inr special
  left
  let P := fun z => h.exposedHere i z ∧ h.level z = h.level x
  have closed (e) (me : e ∈ t.dummy) (lab : F e = j) (z) (pz : P z)
      (hit : Adj t.A e.1 z) : P e.2 := by
    rcases h.direct_transfer hi pz.1 me hit with ⟨inH,lv⟩|⟨rfl,eq⟩
    · exact ⟨inH,lv.trans pz.2⟩
    exact (special ⟨lab,by rw [← pz.2];exact eq⟩).elim
  obtain ⟨v,first,direct⟩ := tag j P closed _ tail ⟨mx,rfl⟩
  exact (h.codeForest run).unique first head ▸ direct

end GMP.Panels.FrozenChart

import GMP.Common.Gate
import GMP.Panels.CodeInside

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

theorem continues_inside (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (here : h.exposedHere i x) (tail : (h.code x).2 = some z) (head : (h.code y).1 = some z)
    (mem : y ∈ h.members i) : h.exposedHere i y ∧ h.level y = h.level x := by
  obtain ⟨F,tag⟩ := Charted.tagged run
  let P := fun v => v ∈ h.members i → h.exposedHere i v ∧ h.level v = h.level x
  have closed (e) (me : e ∈ t.dummy) (_ : F e = z) (v) (pv : P v)
      (hit : Adj t.A e.1 v) : P e.2 := by
    intro mb
    obtain ⟨inside,lv⟩ := pv (h.inward hi.1 me mb hit)
    rcases h.direct_transfer hi inside me hit with ⟨inH,level⟩|⟨rfl,_⟩
    · exact ⟨inH,level.trans lv⟩
    exact ((h.split hi.1).2.2 mb).elim
  obtain ⟨v,first,direct⟩ := tag z P closed _ tail (fun _ => ⟨here,rfl⟩)
  obtain rfl := (h.codeForest run).unique first head
  exact direct mem

end GMP.Panels.FrozenChart

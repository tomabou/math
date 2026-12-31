import Rank2.OnlineFrame.Choose
import Rank2.Forest.FrameBits
import Rank2.UniformForest.Stream
import Rank2.UniformForest.Series
import Rank2.UniformForest.All
import Rank2.Online.Composite

/-! After each update the short function-update chain is flushed to
the logical flag table, then one label per row is decoded directly
into a vector. No deferred chain persists to the next update. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open UniformForest Numbered

abbrev NamesTable (I J : Type) [Numbered I] := Vector (J ⊕ I) (size I)

def readNames [Numbered I] (v : NamesTable I J) (i : I) := v.get (code i)

variable [Fintype I] [Fintype J] [Numbered I] [Numbered J] [Address I] [Address J]
  [Listing I] [Listing J] [Ranked I] [Ranked J]

@[macro_inline] def reportEC [DecidableEq I] [DecidableEq J]
    (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32) (h : 1024 ≤ c)
    (L : Labels I J) : EC (report (A:=A) L) c 101 := by
  have h₀ : Listing.fee (Cells I J) ≤ 98 := by
    change Listing.fee I+(Listing.fee J+Listing.fee I+1)+1 ≤ _
    omega
  exact (EC.pair (EC.tab (fun i : Cells I J => EC.flag (pattern L i) (by omega)) (by omega))
    EC.snd).mono le_rfl (by omega)

@[macro_inline] def one (h : 1024 ≤ c) (i : I) :
    Marks (marked (J:=J) i) id c 3 := by
  let s : Queue.Stream (J ⊕ I) := ⟨size (J ⊕ I),code.symm⟩
  have hs : s.items = ordered Finset.univ := Ranked.listed _
  unfold Program.marked
  rw [← hs]
  let t := s.first (c:=c) (b:=0) (f:=cell i) (fun j => EC.atIdx EC.fst (i,j) (by omega)) (by omega)
  exact t.chain (g:=fun j => Flow.label (j.getD (.inr i))) (see:=id) (b':=1)
    fun j => Marks.atom (j.getD (.inr i)) rfl le_rfl

@[macro_inline] def markings (hc : 1024 ≤ c) :
    Marks (rows (I:=I) (J:=J)) readNames c (size I*4+1) where
  run h x := UniformDense.fill (fun j => (one (J:=J) hc (code.symm j)).run h x)
  ok := by
    intro K _ _ N h x y hx
    let r (j : Fin (size I)) := (one (J:=J) hc (code.symm j)).run h y
    refine Names.collect (e:=code.toEmbedding) (r:=r) (b:=3) ?_ ?_
    · intro i
      rw [readNames,Measure.value]
      simp only [r,Equiv.toEmbedding_apply]
      rw [(code (I:=I)).symm_apply_apply i]
      exact (one hc i).ok h hx
    exact fun j hj => (hj (code.surjective j)).elim
  same := by
    intro K _ _ h g y
    have hf := UniformDense.fill_same (f:=fun j : Fin (size I) =>
      (one (J:=J) hc (code.symm j)).run h y) (f':=fun j =>
      (one (J:=J) hc (code.symm j)).run g y)
      (fun _ => ⟨((one hc _).same h g y).1,((one hc _).same h g y).2⟩)
    exact ⟨hf.val,hf.work⟩

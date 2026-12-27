import WLMI.Generator.StageTrials

/-! # Ordinary, wide and tall matrices -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open Twin (draw world World)
open LV WLMI.Uniform Epilogue Skin.Final Border Flag.Tiers
variable {C E : Zone} {r n t d a b l m : C → ℕ}

def meanFactor (R : Resources) := R.commonCost + Reduce.C R.q
def worstFactor (R : Resources) := 96010 + Reduce.D R.q

namespace Request
variable (g : Request C r n) {R : Resources} (e : Equipped R)
include g

theorem wide (R : Resources) (hr : ∀ i, 0 < r i) (hn : ∀ i, r i ≤ n i)
    (hw : ∀ i, r i^6 < n i) :
    Built R C r n (fun i => budget (Reduce.C R.q) 2 (n i) (r i))
      (fun i => Reduce.D R.q * n i * r i^3) := by
  refine Built.typed (fun i => Reduce.program ℚ R.q (hr i) (hn i))
    ?_ (fun i => Uniform.wide R.q (hr i) (hn i) (hw i).le) (fun i => .wide (hr i) (hn i) (hw i))
  generate_from [g.rows,g.cols]

include e
theorem positive (hr : ∀ i, 0 < r i) (hn : ∀ i, r i ≤ n i) :
    Built R C r n (fun i => budget (meanFactor R) R.exponent (n i) (r i))
      (fun i => worstFactor R * n i * r i^3) := by
  let p := fun i => n i ≤ r i^6
  apply Built.split (g.cols.le (g.rows.power 6))
  · have h (i : C.pick p) : Domain (r i.val) (n i.val) := ⟨hr _,hn _,i.property⟩
    exact ((g.pick p).ordinary e h).enlarge (fun i => more (hr i.val) (Nat.le_add_right ..) le_rfl)
      (fun i => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
  · let E := C.pick fun i => ¬p i
    have hw (i : E) : r i.val^6 < n i.val := lt_of_not_ge i.property
    exact ((g.pick fun i => ¬p i).wide R (fun i => hr i.val) (fun i => hn i.val) hw).enlarge
      (fun i => more (hr i.val) (Nat.le_add_left ..) (by unfold Resources.exponent; omega))
      (fun i => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))

theorem tall (hn : ∀ i, 0 < n i) (hr : ∀ i, n i < r i) :
    Built R C r n (fun i => budget (meanFactor R+Tall.amount R.q) (R.exponent+1) (n i) (r i))
      (fun i => (worstFactor R+8*Tall.amount R.q) * n i * r i^3) := by
  obtain ⟨s,hs,w⟩ := (g.square (fun i => (hr i).le)).positive e hn (fun _ => le_rfl)
  have a : Emits C (fun i => tree (Tall.reduceCode (K:=ℚ) (r:=r i) R.q (hn i)).program) := by
    generate_from [g.rows,g.cols]
  have b : Emits C (fun i => tree (Tall.outputsCode (K:=ℚ) (n:=n i) (r i)).program) := by
    generate_from [g.rows,g.cols]
  exact ⟨fun i => Tall.surround (r i) R.q (hn i) (s i),
    Makes.pair hs.fst (Emits.seq (Emits.pair (Emits.seq (.leaf .fst) a) (.leaf .snd))
      (Emits.seq hs.snd b)),
    fun i => ⟨Tall.liftTime (hn i) (hr i) R.q (w i).1,.tall (hn i) (hr i) (w i).2⟩⟩

end Request

end WLMI.Setup

import FastLDMI.Audit.Sites.Zone
import FastLDMI.Audit.Sites.Harvest

/-!
The flat-star engine saves recovery information when it constructs
the comparison circuit. Evaluation follows the same local coordinates
as an ordinary engine. The saved data depends only on the packed board.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TF TS2.Fetch
variable {E : Engine V K} {U : List (Entry V K)} {ol : AxesOrder}
    {A : Label V K} {P : List (Label V K)}

variable [DecidableEq K]

theorem local_capture (q : CaptureRows ol B A.site U E m) (a : ReadsEach A.site.zone U) :
    Reads A.site.zone E ∧ ∀ g, AgreeRows A.rows A.normal g →
      CaptureRows ol B (A.withRow g).site U E m := by
  cases q with
  | @run t p E b e y c =>
    refine ⟨?_,fun g v => .run e ?_ c⟩
    · cases c with
      | @store S j D t u v =>
        exact a.joined (ol _) p.result.1 (issue p.result.2 S).result
    exact y.trans (a.front (fun i z => v i (List.mem_toFinset.mp z)) t.result B A.pivot)

variable [Fintype V]

theorem HarvestRows.locality (c : Fintype.card V ≤ 2^k)
    (z : HarvestRows ol h B k A E m) : InFrame d h B A →
    Reads A.site.zone E ∧ ∀ g, AgreeRows A.rows A.normal g →
      HarvestRows ol h B k (A.withRow g) E m := by
  refine HarvestRows.rec
    (motive_1 := fun A E m _ => InFrame d h B A →
      Reads A.site.zone E ∧ ∀ g, AgreeRows A.rows A.normal g →
      HarvestRows ol h B k (A.withRow g) E m)
    (motive_2 := fun P U m _ => ∀ s, (∀ A ∈ P, InFrame d h B A ∧ A.site.zone ⊆ s) →
      ReadsEach s U)
    ?_ ?_ ?_ ?_ z
  · intro A E t e r p
    obtain ⟨w,t⟩ := local_two r p.mem
    exact ⟨w,fun g y => .single e (t _ y)⟩
  · intro A E P U m b t e w v g ih p
    have f := ((w.exact p.ordered).1.correct p.clean ((card_le_univ _).trans c)).1.march
    have r := ih A.site.zone (fun X x =>
      ⟨p.split c w X x,(f.member (show X.site ∈ project P from List.mem_map_of_mem x)).2.1⟩)
    obtain ⟨a,y⟩ := local_capture g r
    exact ⟨a,fun _ u => .branch e w v (y _ u)⟩
  · intro s _
    simp [ReadsEach]
  intro A E P U s t _ _ i j u p
  obtain ⟨⟨a,b⟩,y⟩ := List.forall_mem_cons.mp p
  exact ReadsEach.cons.mpr ⟨⟨b a.active.mem,(i a).1.mono b⟩,j _ y⟩

end FastLDMI.Audit.Sites

import FastLDMI.Audit.Sites.Read

/-!
At every recursive build, the child zones lie within the parent and
each pivot belongs to its child zone. This proves that a normal with
arbitrary prior values outside the current row set gives exactly the
same engine, with exactly the same operation count, and that the built
engine itself only depends on query cells in its parent region.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TF
variable {g : V → K} {E : Engine V K} {U : List (Entry V K)} {ol : AxesOrder}
    {A : Label V K} {P : List (Label V K)}

omit [DecidableEq V] in
theorem reads_leaf {A : Site V K} {i : V} (a : A.pivot ∈ s) (b : i ∈ s) :
    Reads s (leaf A i) := by
  intro f g e
  simp only [leaf,e i b,e A.pivot a]

def Label.withRow (A : Label V K) (f : V → K) : Label V K :=
  ⟨A.rows,A.pivot,f⟩

theorem local_leaf {i : V} (b : i ∈ A.rows) (p : AgreeRows A.rows A.normal g) :
    leaf A.site i = leaf (A.withRow g).site i := by
  simp only [leaf,Label.withRow,Label.site,p i b]

theorem local_two (q : ReadTwo A E m) (a : A.pivot ∈ A.rows) :
    Reads A.site.zone E ∧ ∀ g, AgreeRows A.rows A.normal g → ReadTwo (A.withRow g) E m := by
  cases q with
  | @read i j y =>
    have b : (if i = A.pivot then j else i) ∈ A.rows := by
      rw [y]
      split <;> simp
    refine ⟨reads_leaf (List.mem_toFinset.mpr a) (List.mem_toFinset.mpr b),fun g p => ?_⟩
    rw [local_leaf b p]
    exact ReadTwo.read (A:=A.withRow g) y

variable [DecidableEq K]

theorem local_stitch (q : StitchRows ol B A.site U E m) (a : ReadsEach A.site.zone U) :
    Reads A.site.zone E ∧ ∀ g, AgreeRows A.rows A.normal g →
      StitchRows ol B (A.withRow g).site U E m := by
  cases q with
  | @run t p J b e y c =>
    refine ⟨a.joined _ _ _,fun g v => .run e ?_ c⟩
    exact y.trans (a.front (fun i z => v i (List.mem_toFinset.mp z)) t.result B A.pivot)

variable [Fintype V]

theorem BuildRows.locality (c : Fintype.card V ≤ 2^k)
    (z : BuildRows ol h B k A E m) : InFrame d h B A →
    Reads A.site.zone E ∧ ∀ g, AgreeRows A.rows A.normal g →
      BuildRows ol h B k (A.withRow g) E m := by
  refine BuildRows.rec
    (motive_1 := fun A E m _ => InFrame d h B A →
      Reads A.site.zone E ∧ ∀ g, AgreeRows A.rows A.normal g →
      BuildRows ol h B k (A.withRow g) E m)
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
    obtain ⟨a,y⟩ := local_stitch g r
    exact ⟨a,fun _ u => .branch e w v (y _ u)⟩
  · intro s _
    simp [ReadsEach]
  intro A E P U s t _ _ i j u p
  obtain ⟨⟨a,b⟩,y⟩ := List.forall_mem_cons.mp p
  exact ReadsEach.cons.mpr ⟨⟨b a.active.mem,(i a).1.mono b⟩,j _ y⟩

end FastLDMI.Audit.Sites

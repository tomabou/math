import NR53.PageBudget

/-! The expanded packet agrees extensionally, including padding, with the logical sequential update. No equality test of arrays is executed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
open Phys.Bands
namespace Pages
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}
variable {U : List (Fin x.width)} {δ : ℝ}
open Replace
variable {z' : Record F} {i₀ : Fin x.width}

section
variable (v₀ : ValidInput lit x U)

include v₀

theorem decoded_at (a : o < x.count) :
    decoded (draft x (update lit x)) o = x.newFlags o := by
  let b := update lit x
  have r := v₀.result.1
  obtain ⟨d,j,m,l⟩ := owner r.partition v₀.source.last a
  have f := r.correct.pin _ d _ m
  rw [← l] at f
  change (b.2.2.1.1 (assign b.1 x.count o)).1 = (x.newFlags o).1 at f
  rw [decoded]
  change ((b.2.2.1.1 (assign b.1 x.count o)).1, (fun _ => 0), (x.flags o).2.2.1 - x.spent o,
    (x.flags o).2.2.2.1,(x.flags o).2.2.2.2) = x.newFlags o
  rw [f,Job.newFlags,tab_in _ _ a,Job.actions,tab_in _ _ a]

theorem read_at (a : o < x.count) (i : Fin x.width) :
    readCell (draft x (update lit x)) o i.val = x.newCols o i.val := by
  let b := update lit x
  let k := assign b.1 x.count o
  obtain ⟨_,_,_,_,_,_,_,_,u,_⟩ := v₀.licensed
  have r := v₀.result.1
  obtain ⟨d,j,m,l⟩ := owner r.partition v₀.source.last a
  change o = cut b.1 k+j at l
  have e := fee_diff v₀.source u (r.partition.walk k d) m
  have w := fee_next (o:=cut b.1 k) (j:=j) u (by rwa [← l])
  have h := r.correct.column _ d _ m i
  change Delayed.query b.2.2.1 k i.val ((x.session _).timeAt (cut b.1 k) j)
    ((x.session _).timeAt (cut b.1 k) (j+1)) =
    rectangle x.count x.width x.newCols (cut b.1 k+j) i.val at h
  rw [Session.timeAt,Session.timeAt,w,← e,← l,rectangle_in _ a i.isLt,two_mul,two_mul] at h
  exact h

theorem reproduce : packet (draft x (update lit x)) = x.refreshed := by
  have q : tab (0,(fun _ => 0),0,0,fun _ => false) x.count
      (decoded (draft x (update lit x))) = x.newFlags := by
    funext j
    by_cases b : j < x.count
    · rw [tab_in _ _ b]
      exact decoded_at v₀ b
    rw [tab_out _ _ (le_of_not_gt b),Job.newFlags,tab_out _ _ (le_of_not_gt b)]
  have y : rectangle x.count x.width (readCell (draft x (update lit x))) = x.newCols := by
    funext j i
    by_cases b : j < x.count
    · by_cases h : i < x.width
      · rw [rectangle_in _ b h]
        exact read_at v₀ b ⟨i,h⟩
      simp only [Job.newCols,rectangle,tab_in _ _ b,tab_out _ _ (le_of_not_gt h)]
    simp only [Job.newCols,rectangle,tab_out _ _ (le_of_not_gt b)]
  exact congrArg₂ (fun d e => (x.count,(x.width,d),e)) q y

end

/-! The interval owner table is built by one loop. Each output field entry is then obtained using scalar operations and cell reads. -/
theorem fixed_read {X : Type} {v : X → Draft F} {a i : X → ℕ}
    (y : Fixed F v) (o : Fixed F a) (u : Fixed F i) :
    Fixed F (fun j => readCell (v j) (a j) (i j)) := by
  have k := y.snd.snd.snd.get o
  have f := y.fst.fst.snd.fst.snd
  have t := (f.get o).snd.snd
  have b := t.fst.minus (f.get (y.snd.fst.snd.get k).snd).snd.snd.fst
  have c := b.plus t.snd.fst
  exact Delayed.fixed_query y.snd.snd.fst k u (b.plus b) (c.plus c)

end Pages

end NR53.Postorder.Split

import NR15.Canvas.Cost
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 480000
noncomputable section
namespace NR15.Canvas.Arc
open NR53 NR53.Nested NR53.Nested.Grove Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r l d : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F} {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}
  {H : ι → ℕ} {u : Ids}

/-- Keep the columns of a chain only on the zone of its topmost slot. -/
abbrev Data (F : Type) := Entry F × Ids
abbrev Result (F : Type) := (Entry F × Mem ℕ) × Grid F

def sites (w : Grove) (t : ℕ) : Ids :=
  enumerate (w.mask (w.roots.2 t)) w.width

def locate (u : Ids) := bucket u.2 (fun _ => true) u.1

def matrix (x : Data F) :=
  rectangle x.1.2.1.d (x.1.2.1.d + x.2.1)
    (fun i j => x.1.2.1.contact i (x.2.2 j))

def job (x : Data F) : NR53.Job F :=
  ((x.1.2.1.d,x.1.2.1.d),x.1.2.2.2,matrix x)

def block (x : Data F) : Result F :=
  ((x.1,locate x.2),wide (job x) (x.1.2.1.d+x.2.1))

def answer (r : Result F) (i j : ℕ) :=
  let x := r.1.1.2
  if x.1.loc j < i+1 then x.2.1 (i+1) (x.1.loc j)
  else x.2.1 (i+1) i * x.1.column i j + r.2 i (r.1.2 j-1)

theorem count (w : Grove) (t : ℕ) : (sites w t).1 ≤ #(w.area (w.roots.2 t)) := by
  have a : Lists _ w.width (sites w t) := enumerate_spec _ _
  rw [←card_range (sites w t).1]
  apply card_le_card_of_injOn (sites w t).2
  · exact fun i h => mem_filter.mpr ⟨mem_range.mpr (a.valid i (mem_range.mp h)).1,
      (a.valid i (mem_range.mp h)).2⟩
  exact fun i hi j hj => a.inject _ (mem_range.mp hi) _ (mem_range.mp hj)

theorem identified (m : j ∈ w.area (w.roots.2 t)) :
    ∃ i < (sites w t).1, (sites w t).2 i = j ∧ locate (sites w t) j = i+1 := by
  obtain ⟨e,f⟩ := mem_filter.mp m
  obtain ⟨i,a,b⟩ := (enumerate_spec _ _).all _ (mem_range.mp e) f
  rcases bucket_good (sites w t).2 (fun _ => true) (sites w t).1 j with
    ⟨_,q⟩ | ⟨i,h,_,u,v⟩
  · exact (q _ a rfl b).elim
  exact ⟨i,h,u,v⟩

theorem answer_eq (a : Entry F) (m : j ∈ w.area (w.roots.2 t)) (h : i < a.2.1.d) :
    answer (block (a,sites w t)) i j = val a.2 i j := by
  obtain ⟨k,e,f,y⟩ := identified m
  have q : k < a.2.1.d + (sites w t).1 := by omega
  unfold answer val block
  dsimp only
  rw [y,Nat.add_sub_cancel]
  suffices wide (job (a,sites w t)) (a.2.1.d+(sites w t).1) i k = dot a.2.2.2 a.2.1.contact a.2.1.d i j by rw [this]
  dsimp only [wide,job]
  rw [rectangle_in _ h q]
  unfold dot
  refine sum_congr rfl ?_
  intro u _
  change _ * matrix (a,sites w t) u.val k = _
  dsimp only [matrix]
  rw [rectangle_in _ u.isLt q,f]

end NR15.Canvas.Arc


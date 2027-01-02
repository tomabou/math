import NR15.Tier.Leading

/-! The initial two outer products for a single pair. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open Module Finset Active Incidence Factorization
variable {F R I : Type} [Field F] [DecidableEq I] [Fintype R]
  (A : I × Bool → R → F) (key : Label I → ℤ)

def functional (u : R → F) : Dual F (Space F R I) where
  toFun x := x.1 u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinate (i : I × Bool) : Dual F (Space F R I) where
  toFun y := y.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def piece (i : I) (b : Bool) : Atom (Label I) F :=
  ⟨fun x => row A x (A (i,b)), fun y => column A y (i,b)⟩

theorem lead_mate (h : Price key) {x : Label I} {i : I} {b : Bool}
    (q : Lead key (piece A i b).r x) :
    i ∉ x ∧ Lead key (piece A i (!b)).c (insert i x) := by
  have no : i ∉ x := fun g => q.1 (row_kill A x g b)
  have swap (s : Label I) (ns : i ∉ s) :
      (piece A i (!b)).c (insert i s) ≠ 0 ↔ (piece A i b).r s ≠ 0 := by
    cases b <;> simp [piece,(row_column A s i ns).1,(row_column A s i ns).2]
  refine ⟨no,(swap _ no).mpr q.1,?_⟩
  intro y u
  have m : i ∈ y := by_contra (fun n => u (outside A y i n (!b)))
  have r := h.add i x (y.erase i) no (notMem_erase _ _)
  rw [insert_erase m] at r
  have e := q.2 _ ((swap (y.erase i) (notMem_erase _ _)).mp (by rwa [insert_erase m]))
  omega

theorem leaf_of_row (h : Price key) {x : Label I} {i : I} {b : Bool}
    (q : Lead key (piece A i b).r x) : (standard A key).Ready {i} := by
  let a := standard A key
  let y := insert i x
  obtain ⟨no,t⟩ := lead_mate A key h q
  have cx : a.col x = false := row_role A key (u := A (i,b)) q.1
  have cy : a.col y = true := column_role A key (u := (i,!b)) t.1
  have gx : x ∈ a.good := hit A key (functional (A (i,b))) q
  have gy : y ∈ a.good := hit A key (coordinate (i,!b)) t
  have ne : y ≠ x := fun eq => Bool.noConfusion (cy.symm.trans ((congrArg a.col eq).trans cx))
  refine ⟨{x,y},?_,?_,?_,?_,?_,leaf_route i x⟩
  · simp [ne.symm]
  · simpa using And.intro gx gy
  · intro s hs u hu j n
    have v : j ≠ i := by simpa using n
    simp only [mem_insert,mem_singleton] at hs hu
    rcases hs with rfl|rfl <;> rcases hu with rfl|rfl <;> simp_all [y]
  · have empty : used a.col {x,y} {i} = ∅ := by
      ext j
      simp [mem_used,cx,cy]
      rintro rfl
      exact no
    refine ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_insert_self ..,cx⟩⟩,?_,?_⟩
    · change 2*(used a.col {x,y} {i}).card ≤ _
      simp [empty]
    · intro s hs
      exact le_trans (card_le_card ((sdiff_subset).trans inter_subset_right)) (by simp)
  · let f : Pieces I F := fun z => if z = x then piece A i b else piece A i (!b)
    refine ⟨f,?_,?_⟩
    · intro z hz
      change (f z).Own key a.col z
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · simpa [Atom.Own,cx,f] using q
      · simpa [Atom.Own,cy,ne,f] using t
    · funext s u
      cases b <;> simp [Value,ne.symm,ne,f,Atom.atPair,piece,Data.amount,val_eq,add_comm]

variable [Fintype I]

theorem leaf [Nontrivial I] (h : Price key) (links : Linked A key) (i : I) :
    (standard A key).Ready {i} := by
  classical
  have z : ({i} : Finset I) ≠ univ := by
    obtain ⟨j,n⟩ := exists_ne i
    intro e
    exact n (mem_singleton.mp (e.symm ▸ mem_univ j : j ∈ ({i} : Finset I)))
  obtain ⟨x,y,g⟩ := links {i} (singleton_nonempty _) z
  have w : ∃ b, (piece A i b).r x ≠ 0 := by
    by_contra! t
    apply g
    exact show (standard A key).amount {i} x y = 0 from by
      simp only [Data.amount,sum_singleton,val_eq,
        show row A x (A (i,false)) = 0 from t false,
        show row A x (A (i,true)) = 0 from t true,zero_mul,zero_add]
  obtain ⟨b,xb⟩ := w
  let s := univ.filter (fun z => (piece A i b).r z ≠ 0)
  obtain ⟨u,hu,v⟩ := exists_min_image s key ⟨x,mem_filter.mpr ⟨mem_univ _,xb⟩⟩
  exact leaf_of_row A key h (x := u) (b := b)
    ⟨(mem_filter.mp hu).2,fun z p => v z (mem_filter.mpr ⟨mem_univ _,p⟩)⟩

end NR15.Tier.Exterior

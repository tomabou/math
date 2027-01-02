import NR53.SlotRunWrite
import NR53.SlotRunMix
import NR53.SlotRunToken

/-! For the pivot page, a selector is inherited precisely when the former pivot matches and its depth is positive. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

def linkValue (j a s k : ℕ) (z : Selector) : Selector :=
  if k = 0 ∨ a ≠ j then (k,s) else z

theorem read_table (p : ℕ) (tip : Mem ℕ) (j i : ℕ) :
    (event x p tip o).bind.tables j i =
    if i < x.width ∧ center x o i = j then
      linkValue j (point x o i) (loc x o j) (act x p tip o j).depth ((act x p tip o j).table i)
    else zeroSel := by
  let b := (event x p tip o).bind
  have a : b.tables j i =
      if i < x.width ∧ b.1.now i = j then b.chosen i else zeroSel :=
    stripe_at b.1.now (fun _ _ => zeroSel) b.chosen b.1.extent j i
  rw [a]
  by_cases e : i < x.width
  · have y : b.1.now i = center x o i := now_eq _ _ _ e
    rw [y]
    by_cases z : center x o i = j
    · rw [ite_eq_left ⟨e,z⟩,ite_eq_left ⟨e,z⟩]
      have t : b.1.old i = point x o i := old_eq _ _ _ e
      have r : b.idx j = loc x o j := idx_eq _ _ _ _ _
      simp only [Bind.chosen,y,z,t,r,linkValue]
      rfl
    simp [z]
  simp [e]

theorem table_yes (p : ℕ) (tip : Mem ℕ) (z : peak x o = j)
    (e : i < x.width) (u : touches x o i = true) :
    (event x p tip o).bind.tables j i =
      linkValue j (headAt x o i) (loc x o j) (act x p tip o j).depth ((act x p tip o j).table i) := by
  rw [read_table,ite_eq_left ⟨e,by rw [center,ite_eq_left u,z]⟩,point,ite_eq_left u]

theorem table_no (p : ℕ) (tip : Mem ℕ) (g : Nested x) (h : o < x.count)
    (z : peak x o = j) (r : i < x.width → touches x o i ≠ true) :
    (event x p tip o).bind.tables j i = zeroSel := by
  rw [read_table,ite_eq_right]
  exact fun w => r w.1 ((center_hit g h).1 (w.2.trans z.symm))

/-! A single appended record represents the entire new selector vector. -/
namespace Models
variable {u : Token} (q : Models x o j u (act x p tip o j))

include q

theorem selected (g : Nested x) (h : o < x.count) (e : j < x.width)
    (z : peak x o = j) (a : headAt x o j = j)
    (b : k < u.size) (l : i < x.width) (v : touches x (u.chain k) i = true)
    (w : 0 < k → touches x (u.chain (k-1)) i ≠ true) :
    (event x p tip o).bind.tables j i = mark x j i k (u.chain k) := by
  have r : touches x o j = true := z ▸ (g.has _ h).2
  rw [table_yes p tip z l (q.extend_mem g h e r b l v),q.shared k b a _ l v,
    linkValue,← q.size,ite_eq_right]
  · exact q.found k b i l v w
  exact not_or.mpr ⟨(Nat.zero_lt_of_lt b).ne',not_not.mpr rfl⟩

theorem latest (z : peak x o = j) (l : i < x.width) (v : touches x o i = true)
    (w : 0 < u.size → touches x (u.chain (u.size-1)) i ≠ true) :
    (event x p tip o).bind.tables j i = mark x j i u.size o := by
  rw [table_yes p tip z l v,linkValue,← q.size,mark,q.absent i (fun _ => w)]

theorem grow (g : Nested x) (h : o < x.count) (e : j < x.width)
    (z : peak x o = j) (a : headAt x o j = j) :
    Models x (o+1) j (u.grow (loc x o j+1) o)
      ((act x p tip o j).extend (loc x o j+1) ((event x p tip o).bind.tables j)) := by
  have r : touches x o j = true := z ▸ (g.has _ h).2
  have b : (u.grow (loc x o j+1) o).size = u.size+1 := rfl
  have c : (u.grow (loc x o j+1) o).chain = store u.chain u.size o := rfl
  have a₀ := q.keep g h e
  refine ⟨congrArg (fun v => (v,((true,loc x o j+1,1) : Pointer))) q.root,
    congrArg Nat.succ q.size,?_,?_,?_,?_⟩
  · intro k t
    rw [b] at t
    rw [c]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with f|f
    · rw [f,store_same];exact ⟨Nat.lt_succ_self _,z,r⟩
    rw [store_other _ _ f.ne];exact a₀.clock k f
  · intro k t d i l
    rw [b] at t
    rw [c]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with f|f
    · rw [f,store_same];exact fun w => (head_add w).trans z
    rw [store_other _ _ f.ne];exact a₀.shared k f d i l
  · intro i t
    rw [b,c,Nat.add_sub_cancel,store_same] at t
    exact table_no p tip g h z (fun l => t l (Nat.succ_pos _))
  intro k t i l v w
  rw [b] at t
  rw [c] at w v ⊢
  have y : 0 < k → touches x (u.chain (k-1)) i ≠ true := by
    intro d
    have y := w d
    rwa [store_other _ _ (by omega : k-1 ≠ u.size)] at y
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with f|f
  · subst k
    rw [store_same] at v ⊢
    exact q.latest z l v y
  rw [store_other _ _ f.ne] at v ⊢
  exact q.selected g h e z a f l v y

end Models

end NR53.Branched.Restitch.Slim

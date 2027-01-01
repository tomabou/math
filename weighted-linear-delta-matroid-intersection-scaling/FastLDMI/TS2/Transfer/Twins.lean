import FastLDMI.TS2.Oracle.Request

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
open Pulse (ref read put tab mask bit roll bind_val bind_time ref_val ref_time tab_val tab_le
  test test_val test_time mask_val mask_le roll_val roll_le fill fill_val fill_time cell cell_val cell_time)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype I] [DecidableEq I] {s : Slots V} {B : Matrix V V K}
    {h : V → V} {f r : V → K} {D E : Finset V} {u : Axis V} {p : Strip.Rig I (V ⊕ V)}
    {m n k l N : ℕ} {β : MM.Bank}

def hub : V ⊕ V → V ⊕ V := Sum.elim inl inl

theorem binary (V : Type) : Binary (@hub V) := by
  refine ⟨?_,?_⟩
  · rintro (i|i) <;> rfl
  rintro (i|i)
  all_goals
    refine ⟨inr i,⟨rfl,Sum.inl_ne_inr⟩,?_⟩
    rintro (j|j) ⟨v,h⟩
    · exact (h rfl).elim
    exact congrArg inr (Sum.inl.inj v)

theorem whole (d : Finset V) : Whole hub (d.disjSum d) := by
  rintro (i|i) x (j|j) y
  all_goals
    have e : j = i := Sum.inl.inj y
    subst j
    simpa using x

theorem join_right {D : Finset (V ⊕ V)} (z : Whole hub D) :
    D.toRight.disjSum D.toRight = D := by
  ext (i|i)
  · simp only [inl_mem_disjSum,mem_toRight]
    exact ⟨fun x => z _ x _ rfl,fun x => z _ x _ rfl⟩
  simp

theorem clean (v : s.Pure B) (u : s.usable = univ) : Clean hub (s.pair B) univ := by
  refine ⟨binary _,⟨fun _ => v.alt.diag _,fun _ _ => v.alt.skew _ _⟩,fun _ _ _ _ => mem_univ _,?_⟩
  intro t _ w r
  have y : Reg (s.pair B) (t.toRight.disjSum t.toRight) := by rw [join_right w]; exact r
  have e := v.strict t.toRight ⟨by rw [u]; exact subset_univ _,Projection.usable _ _ _ y⟩ y
  rw [← join_right w,e]
  simp

theorem responds {U : I → Finset (V ⊕ V)}
    (o : Flat.Queries hub (s.pair B) (f ∘ Star.pointer s.hub) U)
    (b : s.Success B f D r) :
    ∃ i, s.Success B f (U i).toRight r := by
  obtain ⟨i,g⟩ := (o.exact (r ∘ Star.pointer s.hub)).mp
    ⟨_,subset_univ _,whole D,b⟩
  exact ⟨i,by rw [Slots.Success,join_right (o.whole i)]; exact g⟩


end
end FastLDMI.TS2.Transfer

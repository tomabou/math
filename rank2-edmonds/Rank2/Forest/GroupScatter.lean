import Rank2.Forest.GroupWrite

/-! Per-item and total work for the shared directory. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace GroupWrite

variable {I J K : Type} {A : Wire} [Fintype I] [Fintype J] [DecidableEq J]
    [Field K] [DecidableEq K] {g : Gauge K} {x : A K}
    {owner : I → J} {ok : I → Prop} [DecidablePred ok]
    {r : I → Code A (Addr J)} {q : I → Code A Flag}

omit [Fintype J] in
theorem codes_update (v : J → Option I) (j : J) (i : I) :
    codes (Function.update v j (some i)) = Function.update (codes v) j (encode (some i)) := by
  funext k
  by_cases he : k = j <;> simp [codes,he]

variable {h₀ : K → ℕ}

omit [Fintype J] in
theorem assignedAt (v : J → Option I) (i : I)
    (hr : Meets ((r i).run h₀ x) (owner i) 12 0)
    (hq : Meets ((q i).run h₀ x) (decide (ok i)) 24 0) :
    Meets ((assign r q i).run h₀ (x,codes v))
      (codes (scatter owner ok i v)) 39 0 := by
  have ht : Meets ((Code.seq (Code.fst (B:=Directory J)) (q i)).run h₀ (x,codes v))
      (decide (ok i)) 24 0 :=
    seq_meets (p:=Code.fst (B:=Directory J)) (q:=q i) (w:=0) (b:=0) (w':=24) (b':=0) ⟨rfl,le_rfl,le_rfl⟩ hq
  apply cond_meets (w':=14) (b':=0) ht
  by_cases he : ok i
  · rw [ite_eq_left (decide_eq_true he),scatter,ite_eq_left he,codes_update]
    simp only [Meets,Code.run,Run.bind,Run.pure,Run.step,hr.1]
    exact ⟨trivial,by have := hr.2.1; omega,by have := hr.2.2; omega⟩
  rw [ite_eq_right (mt of_decide_eq_true he),scatter,ite_eq_right he]
  exact ⟨rfl,Nat.zero_le _,le_rfl⟩

theorem appliedAt (hr : ∀ i, Meets ((r i).run h₀ x) (owner i) 12 0)
    (hq : ∀ i, Meets ((q i).run h₀ x) (decide (ok i)) 24 0)
    (l : List I) :
    Meets ((applyAll r q l).run h₀ x)
      (codes (winners owner ok l)) (Fintype.card J*3+l.length*39) 0 := by
  induction l with
  | nil =>
    rw [applyAll]
    exact Code.tab_meets (w:=1) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  | cons i l ih =>
    exact (keep_meets ih (assignedAt _ _ (hr i) (hq i))).weaken
      (by rw [List.length_cons,Nat.succ_mul,Nat.add_assoc]) le_rfl


omit [Fintype J] in
theorem assigned (v : J → Option I) (i : I)
    (hr : Meets ((r i).run (height g) x) (owner i) 12 0)
    (hq : Meets ((q i).run (height g) x) (decide (ok i)) 24 0) :
    Meets ((assign r q i).run (height g) (x,codes v))
      (codes (scatter owner ok i v)) 39 0 :=
  assignedAt v i hr hq

theorem applied (hr : ∀ i, Meets ((r i).run (height g) x) (owner i) 12 0)
    (hq : ∀ i, Meets ((q i).run (height g) x) (decide (ok i)) 24 0)
    (l : List I) :
    Meets ((applyAll r q l).run (height g) x)
      (codes (winners owner ok l)) (Fintype.card J*3+l.length*39) 0 :=
  appliedAt hr hq l

end GroupWrite
end Rank2.Forest

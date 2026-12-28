import GMP.Panels.Fragment

/-!
# Deleting a later scanned vertex on a stored arm
-/

namespace GMP.Panels.Fragment

open UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V F : Type} [DecidableEq V] [Field F]
  {c : Config V} {t : State V F} {z b x y : V} {P : List V}

theorem cut (arm : SplitArm c t z x P) (parts : c.ArmParts t)
    (miss : t.labeled b = false) (mem : b ∈ P) (nd : P.Nodup) :
    ∃ w, SplitArm c t w x (suffix P b) := by
  have off (v) (a : InnerPiece t v) : b ∉ t.frag v :=
    fun h => Bool.noConfusion (miss.symm.trans ((parts v a.labeled a.live).member h).1)
  induction arm with
  | last p => exact (off _ p mem).elim
  | @cons z a w x Q p _ _ _ _ tail ih =>
    obtain ⟨_,nd',_⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp ((List.mem_append.mp mem).resolve_left (off _ p)) with rfl|mb
    · rw [suffix_of_simple nd]
      exact ⟨_,tail⟩
    obtain ⟨l,r,e⟩ := List.append_of_mem mb
    have eq : t.frag z ++ a :: Q = (t.frag z ++ a :: l) ++ b :: r := by simp [e]
    obtain ⟨v,result⟩ := ih mb (List.nodup_cons.mp nd').2
    have sm := (List.nodup_cons.mp nd').2
    rw [e] at result sm
    rw [suffix_of_simple sm] at result
    rw [eq] at nd ⊢
    rw [suffix_of_simple nd]
    exact ⟨v,result⟩

variable [Fintype V] [DecidableEq F]

theorem earlier (arm : SplitArm c t z x P) (parts : c.ArmParts t)
    (seals : c.ArmSeals t) (core : c.Core t) (nd : P.Nodup)
    (live : t.retired y = false) (mem : y ∈ P)
    (cover : HasCover t.A (P.toFinset.erase y)) : c.rank t y ≤ c.rank t x := by
  have bound (v) (a : InnerPiece t v) (m : y ∈ t.frag v) : c.rank t y ≤ c.rank t v :=
    ((parts v a.labeled a.live).member m).2.resolve_right
      (fun bad => Bool.noConfusion (live.symm.trans bad.1))
  induction arm with
  | last p => exact bound _ p mem
  | @cons z a w x Q p known parent lt next tail ih =>
    rcases List.mem_append.mp mem with inside|other
    · exact (bound _ p inside).trans (lt.le.trans tail.bound)
    obtain ⟨_,nd',dis⟩ := List.nodup_append.mp nd
    obtain ⟨off,simple⟩ := List.nodup_cons.mp nd'
    have hd : PrependPiece c t z a x Q.toFinset := by
      refine ⟨p.piece parts seals,lt.trans_le tail.bound,?_,?_,known,parent,tail.later lt next⟩
      · rw [← List.toFinset_cons]
        exact disjoint_left.mpr fun _ m n =>
          dis _ (List.mem_toFinset.mp m) _ (List.mem_toFinset.mp n) rfl
      · exact fun m => off (List.mem_toFinset.mp m)
    rw [List.toFinset_append,List.toFinset_cons] at cover
    have away : y ∉ (t.frag z).toFinset :=
      fun m => dis _ (List.mem_toFinset.mp m) _ other rfl
    obtain ⟨ne,rest⟩ := cover_tail hd core away cover
    exact ih simple ((List.mem_cons.mp other).resolve_left ne) rest

end GMP.Panels.Fragment


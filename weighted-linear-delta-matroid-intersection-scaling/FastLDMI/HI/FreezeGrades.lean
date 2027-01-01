import FastLDMI.HI.Prune

/-!
# Integral grades on the start-of-round table
-/
namespace FastLDMI.HI.Good
open LDMI Finset Frozen Ledger

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] [Fintype T] [Fintype I] [Fintype R]
    {z : Schedule T I R} {A : Mat (Axes T I) K} {S : Session T I R K}
    {x : V T I R} (h : Good z A S)
include h

theorem grade_label (m : x ∈ S.board.assigned) :
    Grade S.round (S.freeze.level S.round x) := by
  rw [S.assigned m]
  have := h.trees.toForest.bounded m
  exact ⟨by omega,by omega,even_two_mul _⟩

theorem grade_known (m : x ∈ S.board.known) :
    Grade S.round (S.freeze.level S.round x) := by
  by_cases t : x ∈ S.board.assigned
  · exact h.grade_label t
  have he := S.board.mem_head.mpr ⟨m,t⟩
  have p := (h.trees.outer _ he).parent
  have := h.trees.toForest.bounded (h.trees.live p)
  rw [S.level,Board.base_head he]
  exact ⟨by omega,by omega,((S.round : ℤ) - S.board.level (S.board.parent x)),by omega⟩

theorem grade_free (m : x ∉ S.board.known) :
    Clear S.freeze.cuts x ∧ S.freeze.level S.round x = (S.round : ℤ) + 1 := by
  constructor
  · intro e he a
    obtain ⟨r,mr,rfl⟩ := prune.original he
    exact m (h.trees.marked (h.log_ok.contains h.trees mr a))
  rw [S.level,h.trees.toForest.unknown m,add_comm]

theorem grades (paid : Paid S) : Grades S.freeze S.round := by
  constructor
  · intro j m
    exact ⟨h.grade_known (mem_bud.mpr m),h.grade_known (mem_tip.mpr m)⟩
  intro i
  by_cases seen : i ∈ S.board.seen
  · obtain ⟨l,r⟩ := h.trees.real_live seen
    have m := h.trees.member l (by rintro ⟨t,e⟩; simp [fst,root] at e)
    have a := h.trees.old_zone l m
    have b : snd i ∈ S.board.zone (S.board.owner (fst i)) :=
      mem_erase.mpr ⟨S.board.label_ne r m,(h.trees.pair m).mp (mem_of_mem_erase a)⟩
    obtain ⟨t,mt,live,eq⟩ := h.log_ok.active _ m
    have e : t.zone = S.board.zone (S.board.owner (fst i)) :=
      (h.log_ok.current _ mt live).2.trans (congrArg S.board.zone eq)
    have charge : (t.zone,t.weight) ∈ S.freeze.cuts :=
      prune.mem.mpr ⟨(membership _).mpr ⟨t,mt,rfl⟩,paid _ mt live⟩
    have p := h.positive i seen
    refine .inr ⟨⟨_,charge,show fst i ∈ t.zone by rw [e]; exact a,
      show snd i ∈ t.zone by rw [e]; exact b⟩,?_,h.grade_label l,?_,h.grade_label r⟩
    · rw [S.assigned l]; omega
    · rw [S.assigned r]; omega
  have l := h.grade_free (x := fst i) (fun m => seen (mem_fst.mp m))
  have r := h.grade_free (x := snd i) (fun m => seen (mem_snd.mp m))
  exact .inl ⟨l.1,r.1,l.2,r.2⟩

end FastLDMI.HI.Good

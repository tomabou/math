import GMP.Bounded.Solver

/-!
# Following an ordered sublist through the full domain translation

These lemmas read the `Safe` rules on the translated code. In particular,
the trace of a subroutine preceding the sublist may change. Only its
result needs to be preserved.
-/

namespace GMP.Execution.Strict

open List

variable {F X Y Z : Type} [Field F] [DecidableEq F]

theorem direct (t : ScalarTerm F X Y) (h : Direct.term t = true) (x : X) :
    t.Safe x = Physical.only (t.eval x) := by
  induction t with
  | input v t ih => exact ih h (v.run x)
  | branch b p q test left right =>
    simp only [Direct.term,Bool.and_eq_true] at h
    rw [ScalarTerm.Safe,ScalarTerm.eval,test h.1.1,left h.1.2,right h.2]
    exact Physical.choose_only _ _ _
  | bind p q first next =>
    simp only [Direct.term,Bool.and_eq_true] at h
    rw [ScalarTerm.Safe,ScalarTerm.eval,first h.1]
    have eq : (fun y => q.Safe (x,y)) = (fun y => Physical.only (q.eval (x,y))) :=
      funext fun _ => next h.2 _
    rw [eq]
    exact Physical.join_only _ (fun y => q.eval (x,y))
  | value | idx | conj | read | size => rfl
  | _ => simp [Direct.term] at h

theorem scalar_result {t : ScalarTerm F X Y} {x : X} {z : Log Y}
    (h : t.protect.Safe x z) : z.1 = (t.eval x).1 := by
  obtain ⟨l,same,_⟩ := t.protect.safe_run x
  rw [same] at h
  change ((t.protect.eval x).1,l) = z at h
  obtain rfl := h
  exact (t.protect_spec x).2.1

theorem result {p : Code F X Y} {x : X} {z : Log Y}
    (h : p.explicit.Safe x z) : z.1 = (p.eval x).1 :=
  (Code.safe_result h).1.trans (p.explicit_spec x).2.1

def Seen (p : Code F X Y) (x : X) (s : List Event) : Prop :=
  ∀ z, p.explicit.Safe x z → s <+ z.2

namespace Seen

variable {s : List Event} {x : X}

theorem first {p : Code F X Y} (q : Code F Y Z) (h : Seen p x s) :
    Seen (.pipe p q) x s := by
  intro z run
  rw [Code.explicit,Code.Safe,Physical.join] at run
  obtain ⟨a,ha,b,_,rfl⟩ := run
  exact sublist_append_of_sublist_left (h a ha)

theorem last {p : Code F X Y} {q : Code F Y Z} (h : Seen q (p.eval x).1 s) :
    Seen (.pipe p q) x s := by
  intro z run
  rw [Code.explicit,Code.Safe,Physical.join] at run
  obtain ⟨a,ha,b,hb,rfl⟩ := run
  rw [result ha] at hb
  exact sublist_append_of_sublist_right ((h b hb).cons .assign)

theorem start {t : ScalarTerm F X Y} (q : Code F (X × Y) Z)
    (pure : Direct.term t.protect = true) (h : s <+ (t.protect.eval x).2) :
    Seen (.bind t q) x s := by
  intro z run
  rw [Code.explicit,Code.Safe,direct _ pure,Physical.join] at run
  obtain ⟨a,ha,b,_,rfl⟩ := run
  change t.protect.eval x = a at ha
  subst a
  exact sublist_append_of_sublist_left h

theorem next {t : ScalarTerm F X Y} {q : Code F (X × Y) Z}
    (h : Seen q (x,(t.eval x).1) s) : Seen (.bind t q) x s := by
  intro z run
  rw [Code.explicit,Code.Safe,Physical.join] at run
  obtain ⟨a,ha,b,hb,rfl⟩ := run
  rw [scalar_result ha] at hb
  exact sublist_append_of_sublist_right ((h b hb).cons .assign)

theorem post {p : Code F X Y} (v : Transfer F Y Z) (h : Seen p x s) :
    Seen (.output p v) x s := by
  intro z run
  rw [Code.explicit,Code.Safe,Physical.post] at run
  obtain ⟨a,ha,rfl⟩ := run
  exact h a ha

end Seen

end GMP.Execution.Strict

import GMP.Adaptive.Program

/-!
# Comparing the two executions at a single call site

Once the volume test is accounted for, the original stopping program
with an appropriate cutoff has the same result and the same cost.
This comparison does not require the general continuation to be a solver.
-/

namespace GMP.Adaptive

open Execution Compact

structure Extra {X : Type} (a b : Log X) (d : ℕ) : Prop where
  same : a.1 = b.1
  count : a.2.length = b.2.length + d

theorem Extra.resume {a b : Log Result} {d : ℕ} (h : Extra a b d) (p : GraphicCode) :
    Extra (Compact.resume back p a) (Compact.resume back p b) d := by
  rcases a with ⟨v,A⟩
  rcases b with ⟨w,B⟩
  have eq : v = w := h.same
  subst w
  have n : A.length = B.length+d := h.count
  rcases v with u | ⟨ids,x⟩
  · exact ⟨rfl,n⟩
  refine ⟨rfl,?_⟩
  simp only [Compact.resume,delay,List.length_append,n]
  omega

def dispatch (L : ℕ) (z : Saved × Bool) : Log Result :=
  choose (pureVal z.2)
    (fun _ => inspect allTests z.1)
    (fun _ => inspect (Shortcut.tests L) z.1)

private theorem compare_step (L : ℕ) (r : Log Context) (u : Log Saved)
    (cnt : r.2 = u.2) (f : Saved → Log Result) (d : ℕ)
    (paid : Extra (join ((test L).eval r.1) (dispatch L)) (f u.1) d) :
    Extra (join r fun y => join ((test L).eval y) (dispatch L)) (join u f) d := by
  refine ⟨paid.same,?_⟩
  have h := paid.count
  simp only [join,List.length_append,List.length_cons,cnt] at h ⊢
  omega

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m))

def chosen := if allowed G L then G.retained.card else L

def overhead := 4*(G.retained.card-L)+17

theorem all_eq :
    inspect allTests (packed G) = inspect (Shortcut.tests G.retained.card) (packed G) := by
  unfold inspect
  rw [(packed_spec G).graph]
  simp only [tests_eq]

private theorem branch_eq :
    dispatch L ((test L).eval (saved G)).1 =
      delay [.guard] (inspect (Shortcut.tests (chosen L G)) (packed G)) := by
  have first : ((test L).eval (saved G)).1 = (packed G,allowed G L) :=
    congrArg Prod.fst (test_run G L)
  rw [first,dispatch,chosen]
  cases isOn : allowed G L
  · rfl
  simp only [pureVal,choose,ite_true,all_eq,delay,List.nil_append,List.cons_append]

theorem compare_probe :
    Extra (probe L (GMP.encode G)) (Compact.probe (chosen L G) (GMP.encode G))
      (overhead L G) := by
  refine compare_step L (prepare.eval (GMP.encode G)) (pack.eval (GMP.encode G))
    rfl (inspect (Shortcut.tests (chosen L G))) _ ?_
  change Extra (join ((test L).eval (saved G)) (dispatch L))
    (inspect _ (packed G)) _
  have cost : ((test L).eval (saved G)).2.length = 4*(G.retained.card-L)+15 :=
    congrArg Prod.snd (test_run G L)
  simp only [join,branch_eq,delay]
  refine ⟨rfl,?_⟩
  simp only [List.length_append,List.length_cons,List.length_nil,cost,overhead]
  omega

theorem compare_run (p : GraphicCode) :
    Extra ((algorithm L p).eval (GMP.encode G))
      ((Compact.algorithm (chosen L G) p).eval (GMP.encode G)) (overhead L G) := by
  rw [execution,Compact.execution]
  exact (compare_probe L G).resume p

end GMP.Adaptive

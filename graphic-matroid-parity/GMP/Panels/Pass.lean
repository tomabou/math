import GMP.Panels.Segment
import GMP.Panels.Fresh

/-!
# Capped central sweep, including all scalar control

The price contains one initial fund, one term per input query, one
term per actual success and allocation of one stack. The outcome,
exhaustion statement and price all refer to the same checked run.
-/

namespace GMP.Panels.Stack.Arena

open GMP.Cost Colors

variable {S X : Type} {n : ℕ} {D : Backend S} (G : Arena D X n)

def Complete (x : X) (u : Front (Fin n)) (s : Desk S) (m : Mask)
    (cap : ℕ) (xs : Traces n) (z : Run (Stack.Result S)) : Prop :=
  ∃ y v ps, G.Present y v z.1.1.1 ∧ G.History x ps y ∧
    z.1.1.2 = (G.labels,G.applied m ps) ∧ z.1.2 = ps.length ∧ ps.length ≤ cap ∧
    (ps.length < cap → G.Exhausts y xs) ∧
    z.2 + G.account y v z.1.1.1 ≤ fund (G.catalog x) u s + 9 + 3*(G.height+1) +
      (G.tariff+35)*xs.length + G.success*ps.length

variable {G} {program : Trial S} {x : X} {xs : Traces n}
  {u : Front (Fin n)} {s : Desk S} {q : Buffer}

/-- A single deterministic call, including setup of the stack and
all decisions to stop early, on an arbitrary valid numerical backend. -/
theorem Runs.pass (r : G.Runs program) (good : G.good x)
    (fit : Fits (G.catalog x) u s) (acc : (G.board x).Accurate u)
    (schedule : G.Scheduled q 0 xs) (length : xs.length = q.size) (m : Mask) (cap : ℕ)
    (cover : cap ≤ G.fuel x) :
    G.Complete x u s m cap xs
      ((Stack.pass program).run (((G.height,cap),q),s,G.labels,m)) := by
  have ready : G.Present x u (s,scratch G.height) :=
    ⟨good,fit,acc,by simp [scratch]⟩
  rw [prepare_eq]
  by_cases zero : cap = 0
  · subst cap
    rw [scan_zero]
    refine ⟨x,u,[],ready,.nil _,rfl,rfl,le_rfl,by simp,?_⟩
    dsimp only [account,state,List.length_nil]
    omega
  have pos := Nat.pos_of_ne_zero zero
  have done := r.segment ready schedule pos m (by simpa using cover)
  rw [length] at done
  obtain ⟨y,v,ps,last,history,out,final,lim,under,cost⟩ := done
  simp only [Nat.zero_add] at final lim under
  rw [scan_pos _ _ _ _ pos]
  refine ⟨y,v,ps,last,history,out,final,lim,under,?_⟩
  dsimp only [account] at cost ⊢
  omega

theorem Law.pass (law : G.Law) (good : G.good x)
    (fit : Fits (G.catalog x) u s) (acc : (G.board x).Accurate u)
    (schedule : G.Scheduled q 0 xs) (length : xs.length = q.size) (m : Mask) (cap : ℕ)
    (cover : cap ≤ G.fuel x) :
    G.Complete x u s m cap xs
      ((Stack.pass (standard D)).run (((G.height,cap),q),s,G.labels,m)) :=
  law.runs.pass good fit acc schedule length m cap cover

end GMP.Panels.Stack.Arena

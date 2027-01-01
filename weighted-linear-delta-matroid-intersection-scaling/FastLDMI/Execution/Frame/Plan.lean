import FastLDMI.Execution.Frame.Grammar
import FastLDMI.Audit.CallTree.Fragments

/-! # Call frames through every branch of an action -/

namespace FastLDMI.CallTree
open Global Numeric.Machine
noncomputable section
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

namespace Plan

def funded {A : Type} {r : Action A} (m : Plan r) : Prop :=
  match m with
  | .calc q => 0 < q.time
  | .number _ q => 0 < q.time
  | .invoke _ q => 4 ≤ q.time
  | .chain p q => p.funded ∧ ∀ x, (q x).funded
  | .branch _ p q => p.funded ∧ q.funded
  | .decode _ p => ∀ x, (p x).funded

theorem frame {A : Type} {r : Action A} (m : Plan r) {y : A} {l : List Piece}
    (d : m.funded) (e : m.performs y l) : Framed l := by
  induction m generalizing l with
  | «calc» q =>
    rw [performs] at e
    obtain ⟨_,rfl⟩ := e
    exact .calculation q d
  | invoke op q =>
    rw [performs] at e
    obtain ⟨u,_,rfl⟩ := e
    exact .service op q u d
  | number p q =>
    rw [performs] at e
    obtain ⟨_,rfl⟩ := e
    exact ((Framed.calculation q d).append (.step .jump)).append (.steps _)
  | chain p q ih jh =>
    rw [performs] at e
    obtain ⟨x,i,j,a,b,rfl⟩ := e
    exact ((ih d.1 a).append (.step .store)).append (jh x (d.2 x) b)
  | branch v p q ih jh =>
    rw [performs] at e
    obtain ⟨i,a,rfl⟩ := e
    refine ((Framed.step .load).append (.step .branch)).append ?_
    cases v
    · exact jh d.2 a
    · exact ih d.1 a
  | decode o p ih =>
    rw [performs] at e
    obtain ⟨x,i,_,a,rfl⟩ := e
    exact ((Framed.step .tag).append ((Framed.step .branch).append (.step .load))).append
      (ih x (d x) a)

end Plan

def Fragment.funded : Fragment → Prop
  | .unit e => job e = none ∧ 0 < e.ticks
  | .effect p _ _ _ => p.funded

theorem Fragment.frame {f : Fragment} {l : List Piece}
    (d : f.funded) (t : f.proceeds l) : Framed l := by
  cases f with
  | unit e =>
    rw [proceeds] at t
    subst l
    exact .single e d.1 d.2
  | effect p => exact p.frame d t

theorem Sequence.frame {l : List Fragment} {i : List Piece}
    (d : ∀ e ∈ l, Fragment.funded e) (t : Sequence l i) : Framed i := by
  induction t with
  | nil => exact .empty
  | cons p _ ih =>
    exact (Fragment.frame (d _ List.mem_cons_self) p).append
      (ih (fun e h => d e (List.mem_cons_of_mem _ h)))

end
end FastLDMI.CallTree


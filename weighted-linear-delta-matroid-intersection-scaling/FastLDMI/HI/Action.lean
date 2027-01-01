import FastLDMI.HI.Move

/-!
# Verification of one search action

The relation records the row responsible for a possible restart.
This same row will delimit the cost of the short-circuiting scan.
-/
namespace FastLDMI.HI
open LDMI Finset Sum

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] [DecidableEq K] [Fintype T] [Fintype I] [Fintype R]
    {z : Schedule T I R} {A : Mat (Axes T I) K} {S : Session T I R K}
    {B : Board T I R K} {H P Q : Finset (V T I R)} {c g u v : V T I R}

def Victory.Valid (A : Mat (Axes T I) K) (w : Victory T I) :=
  (plain A univ).Shortest w.distance 1 w.terminals w.pairs

def Attended (S : Session T I R K) (u : V T I R) :=
  S.cursor ≤ S.board.rank u ∧ Window S.board S.round (S.board.rank u)

def Examined (S : Session T I R K) : Option (Choice T I R) → Prop
  | none => Finished S.board S.round
  | some (u,inl i) => Attended S u ∧ Visit S.board S.round i u
      (S.board.orient u i).1 (S.board.orient u i).2
  | some (u,inr v) => Attended S u ∧ Encounter S.board S.round u v

inductive Action (z : Schedule T I R) (A : Mat (Axes T I) K) (S : Session T I R K) :
    Option (Choice T I R) → Move T I R K → Prop where
  | clock (done : Finished S.board S.round) : Action z A S none (inl S.clock)
  | publish {C u e H a q} (step : Event S.board S.round C H e a)
      (act : Activated S.board C S.round u) (win : Attended S u)
      (alloc : Allocation z S.board.used C.used) :
      Action z A S (some (u,q)) (inl (S.publish C u e H))
  | found {w q} (d : w.distance = S.round) (ok : Victory.Valid A w) :
      Action z A S (some q) (inr w)

namespace Good
variable (ok : Good z A S)
include ok

theorem examined : Examined S (z.scan S) := by
  have idx := ok.trees.toForest.directory z.axis ok.small
  rw [Schedule.scan]
  simp only [Axis.length_eq]
  cases hit : S.board.test _ _ _ _ _ with
  | none => exact idx.test_none ok.trees.toForest ok.table ok.window hit
  | some p =>
    rcases p with ⟨u,q⟩
    obtain ⟨lo,w,p⟩ := idx.test_some ok.trees.toForest ok.table ok.window hit
    cases q <;> exact ⟨⟨lo,w⟩,p⟩

variable (room : 2 * Fintype.card I < Fintype.card R)
include room

theorem discover {i : I} (w : Attended S u) (h : Visit S.board S.round i u
    (S.board.orient u i).1 (S.board.orient u i).2) :
    Action z A S (some (u,inl i)) (z.discover S u i) := by
  obtain ⟨j,new,get,stamp⟩ := ok.spare room
  simp only [Schedule.discover,get]
  exact .publish (.discover h new) (h.activated new) w (.inr ⟨j,stamp,rfl⟩)

omit [DecidableEq K] in
theorem contract (w : Attended S u) (hit : Encounter S.board S.round u v)
    (fork : Fork S.board u v c g P Q) :
    Action z A S (some (u,inr v)) (z.contract S u v c g P Q) := by
  by_cases same : S.board.owner c = S.board.owner g
  · have h : Joint S.board S.round u v c g P Q := ⟨ok.trees.toForest,hit,fork,same⟩
    by_cases ne : c = g
    · subst g
      obtain ⟨j,new,get,stamp⟩ := ok.spare room
      obtain ⟨f,hf,pf,first⟩ := firstStep_spec fork.left (h.nonempty rfl) z.axis
      simp only [Schedule.contract,if_true,get,first]
      exact .publish (.tie h new hf pf ok.small) (h.tie_active new hf pf ok.small)
        w (.inr ⟨j,stamp,rfl⟩)
    simp only [Schedule.contract,if_pos same,if_neg ne]
    exact .publish (.merge h ne ok.small) (h.flat_active ne ok.small) w (.inl rfl)
  obtain ⟨i,j,rfl,rfl,shortest⟩ := hit.shortest ok.trees.toForest fork same ok.table.same
    ok.table.bank (ok.dual.distance ok.table.same _)
  simp only [Schedule.contract,if_neg same]
  exact .found rfl shortest

theorem react {q : Option (Choice T I R)} (found : Examined S q) :
    Action z A S q (z.react S q) := by
  rcases q with _|⟨u,i|v⟩
  · exact .clock found
  · exact ok.discover room found.1 found.2
  have h : Encounter S.board S.round u v := found.2
  simp only [Schedule.react,Axis.length_eq]
  exact ok.contract room found.1 h (ok.trees.toForest.climb h.lhs h.rhs)

theorem action : Action z A S (z.scan S) (z.step S) := ok.react room ok.examined

end Good
end FastLDMI.HI

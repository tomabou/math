import Tests.RenameScan
import GMP.Shortcut.Full

/-!
# The fixed-cutoff enumeration under a permutation of vertex names

Each restricted greedy trial, score and strict improvement decision
is compared separately. The trial masks and the order of the scalar
event tags agree. This includes losing trials, ties and rejections.
-/

namespace GMP.Screen.Names

open GMP.Execution GMP.Reduction.ArrayCode

variable {n m : ℕ} {X Y : Type} {e : Equiv.Perm (Fin n)}
  {a b : Array ℕ} {d f : Cells}

variable {G H : Instance (Fin n) (Fin m)}

def WorkRel (e : Equiv.Perm (Fin n)) (G H : Instance (Fin n) (Fin m))
    (x y : Enumerate.Work) :=
  x.1 = y.1 ∧ Aligned e G H x.2 y.2

theorem Renaming.restrictStep (g : Renaming e G H) (i : ℕ) (hi : i < m)
    (x y : Enumerate.Work) (r : WorkRel e G H x y) :
    ∃ u t E, WorkRel e G H u t ∧ Enumerate.inspect.eval (i,x) = (u,E) ∧
      Enumerate.inspect.eval (i,y) = (t,E) := by
  rcases x with ⟨j,x⟩
  rcases y with ⟨k,y⟩
  change j = k ∧ Aligned e G H x y at r
  obtain ⟨rfl,h⟩ := r
  obtain ⟨u,t,E,rel,A,B⟩ := g.each true i hi x y h
  simp only [direction,ite_true] at A B
  simp only [Enumerate.inspect,Enumerate.chooseLabel,Enumerate.selected,Code.eval,ScalarTerm.eval,
    Execution.join,Execution.choose,carry,ReadView.run,Transfer.run,Index.run,
    op,pureVal,number,A,B]
  by_cases yes : j % 2 = 1
  · simp only [yes]
    exact ⟨(j/2,u),(j/2,t),_,⟨rfl,rel⟩,rfl,rfl⟩
  simp only [yes]
  exact ⟨(j/2,x),(j/2,y),_,⟨rfl,h⟩,rfl,rfl⟩

theorem Renaming.restricted (g : Renaming e G H) (i : ℕ) :
    ∃ a E, Enumerate.restricted.eval (i,GMP.encode G,m) = (((GMP.encode G,m),a),E) ∧
      Enumerate.restricted.eval (i,GMP.encode H,m) = (((GMP.encode H,m),a),E) := by
  let w : Greedy.Working := ((Greedy.start n).1,Array.replicate m false)
  have h : WorkRel e G H (i,(GMP.encode G,m),w) (i,(GMP.encode H,m),w) :=
    ⟨rfl,rfl,rfl,initial e,rfl⟩
  obtain ⟨⟨a,x,c,U⟩,⟨b,y,d,V⟩,E,r,A,B⟩ :=
    iterate g.restrictStep h (i:=0) (k:=m) (by simp)
  change a = b ∧ x = (GMP.encode G,m) ∧ y = (GMP.encode H,m) ∧ Twin e c d ∧ U = V at r
  obtain ⟨rfl,rfl,rfl,_,rfl⟩ := r
  have z : ∃ F, beginScan.eval (GMP.encode G,m) = (((GMP.encode G,m),w),F) ∧
      beginScan.eval (GMP.encode H,m) = (((GMP.encode H,m),w),F) :=
    init (L := .fst (.fst .arg)) (M := .snd .arg)
      (x:=(GMP.encode G,m)) (y:=(GMP.encode H,m)) rfl rfl rfl rfl
  obtain ⟨F,C,D⟩ := z
  unfold beginScan at C D
  simp only [Enumerate.restricted,Code.eval,post,carry,Execution.join,
    ReadView.run,Transfer.run,C,D,A,B]
  exact ⟨U,_,rfl,rfl⟩

private theorem scoreEq (x : GMP.Input) (m i : ℕ) :
    Enumerate.score.eval (i,x,m) =
    Execution.join (Enumerate.restricted.eval (i,x,m)) fun w =>
      post (count.eval (((w.1.1,w.2),w.1.2),0)) (fun z => ((z.1.1.2,z.2),z.1.1.1,z.1.2)) := by
  simp only [Enumerate.score,Code.eval]
  rfl

theorem Renaming.score (g : Renaming e G H) (i : ℕ) :
    ∃ best E, Enumerate.score.eval (i,GMP.encode G,m) = ((best,GMP.encode G,m),E) ∧
      Enumerate.score.eval (i,GMP.encode H,m) = ((best,GMP.encode H,m),E) := by
  obtain ⟨U,E,A,B⟩ := g.restricted i
  have sync : ∃ j F, count.eval (((GMP.encode G,U),m),0) = ((((GMP.encode G,U),m),j),F) ∧
      count.eval (((GMP.encode H,U),m),0) = ((((GMP.encode H,U),m),j),F) :=
    counting n m _ _ U
  obtain ⟨j,F,C,D⟩ := sync
  simp only [scoreEq,A,B,Execution.join,C,D,post]
  exact ⟨(U,j),_,rfl,rfl⟩

theorem Renaming.contest (g : Renaming e G H) (i t : ℕ) (s : Enumerate.Saved) :
    ∃ a E, Enumerate.contestStep.eval (i,t,s,GMP.encode G,m) = ((t,a,GMP.encode G,m),E) ∧
      Enumerate.contestStep.eval (i,t,s,GMP.encode H,m) = ((t,a,GMP.encode H,m),E) := by
  obtain ⟨new,E,A,B⟩ := g.score i
  simp only [Enumerate.contestStep,Enumerate.revisit,Enumerate.improve,Code.eval,
    ScalarTerm.eval,Execution.join,Execution.choose,carry,carryLeft,Transfer.run,
    ReadView.run,pureVal,A,B]
  by_cases yes : (Index.lt.run s.2 new.2).1 = true
  · simp only [yes,ite_true]
    exact ⟨new,_,rfl,rfl⟩
  simp only [yes]
  exact ⟨s,_,rfl,rfl⟩

theorem Renaming.winner (g : Renaming e G H) (t : ℕ) (s : Enumerate.Saved) :
    ∃ a E, Enumerate.winner.eval (t,s,GMP.encode G,m) = ((a,GMP.encode G,m),E) ∧
      Enumerate.winner.eval (t,s,GMP.encode H,m) = ((a,GMP.encode H,m),E) := by
  have loop (k i : ℕ) (b : Enumerate.Saved) :
      ∃ a E, repeatFrom Enumerate.contestStep.eval k i (t,b,GMP.encode G,m) =
          ((t,a,GMP.encode G,m),E) ∧
        repeatFrom Enumerate.contestStep.eval k i (t,b,GMP.encode H,m) =
          ((t,a,GMP.encode H,m),E) := by
    induction k generalizing i b with
    | zero => exact ⟨b,_,rfl,rfl⟩
    | succ k ih =>
      obtain ⟨a,E,U,V⟩ := g.contest i t b
      obtain ⟨c,F,A,B⟩ := ih (i+1) a
      simp only [repeatFrom,U,V,A,B]
      exact ⟨c,_,rfl,rfl⟩
  obtain ⟨a,E,A,B⟩ := loop t 0 s
  simp only [Enumerate.winner,Code.eval,ReadView.run,post,Transfer.run,A,B]
  exact ⟨a,_,rfl,rfl⟩

theorem Renaming.front (g : Renaming e G H) (L : ℕ) :
    SameCheck (Enumerate.front L) (GMP.encode G) (GMP.encode H) := by
  let s : Enumerate.Saved := ((ScalarTrace.fillCells (.bit (F := K)) false m).1,0)
  obtain ⟨a,E,A,B⟩ := g.winner (Enumerate.trials.eval m).1 s
  dsimp only [s] at A B
  simp only [SameCheck,Enumerate.front,Enumerate.search,Enumerate.launch,Enumerate.initial,
    Enumerate.answer,Code.eval,ScalarTerm.eval,pairs_log,Execution.join,Execution.choose,
    carry,post,ReadView.run,Transfer.run,number,flag,A,B]
  by_cases hit : (Index.le.run m L).1 = true
  · simp only [hit,ite_true]
    exact ⟨a.1,true,_,rfl,rfl⟩
  simp only [hit]
  exact ⟨s.1,false,_,rfl,rfl⟩

end GMP.Screen.Names


import Tests.Renaming
import GMP.SpanCheck.Front

/-!
# The three greedy decisions commute with vertex permutations

Both orders of scanning and the later visits to the frozen parent
array have exactly the same list of events after renaming.
-/

namespace GMP.Screen.Names

open GMP.Execution GMP.Reduction.ArrayCode

variable {n m : ℕ} {X Y : Type} {e : Equiv.Perm (Fin n)}
  {a b : Array ℕ} {d f : Cells}

variable {G H : Instance (Fin n) (Fin m)}

def Aligned (e : Equiv.Perm (Fin n)) (G H : Instance (Fin n) (Fin m))
    (x y : Screen.State) : Prop :=
  x.1 = (GMP.encode G,m) ∧ y.1 = (GMP.encode H,m) ∧ Sync e x.2 y.2

def direction (up : Bool) : P (ℕ × Screen.State) Screen.State :=
  if up then offer (.snd (.fst .arg)) else step

theorem backwards (x : GMP.Input) (m i : ℕ) (z : Greedy.Working) :
    step.eval (i,(x,m),z) =
      let T : V Screen.Context (Array ℕ) := .snd (.fst .arg)
      let a := (offer T).eval (m-(i+1),(x,m),z)
      (a.1,[Event.arithmetic,.assign,.arithmetic,.assign] ++ a.2) := by
  simp only [step,Code.eval,ScalarTerm.eval,Execution.join,Index.run,op,number,
    ReadView.run,Transfer.run]
  rfl

theorem Renaming.each (g : Renaming e G H) (up : Bool) (i : ℕ) (hi : i < m)
    (x y : Screen.State) (rel : Aligned e G H x y) :
    ∃ u t E, Aligned e G H u t ∧ (direction up).eval (i,x) = (u,E) ∧
      (direction up).eval (i,y) = (t,E) := by
  rcases x with ⟨x,z⟩
  rcases y with ⟨y,w⟩
  change x = (GMP.encode G,m) ∧ y = (GMP.encode H,m) ∧ Sync e z w at rel
  obtain ⟨rfl,rfl,h⟩ := rel
  let T : V Screen.Context (Array ℕ) := .snd (.fst .arg)
  have go (p : Fin m) := h.offer g p T (GMP.encode G,m) (GMP.encode H,m) rfl rfl
  cases up
  · obtain ⟨u,t,E,s,A,B⟩ := go ⟨m-(i+1),by omega⟩
    simp only [direction,Bool.false_eq_true,ite_false,backwards]
    dsimp only at A B
    rw [A,B]
    exact ⟨((GMP.encode G,m),u),((GMP.encode H,m),t),_,⟨rfl,rfl,s⟩,rfl,rfl⟩
  obtain ⟨u,t,E,s,A,B⟩ := go ⟨i,hi⟩
  exact ⟨_,_,_,⟨rfl,rfl,s⟩,A,B⟩

def beginScan : P Screen.Context Screen.State :=
  start (.fst (.fst .arg)) (.snd .arg)

theorem pairs_log (G : Instance (Fin n) (Fin m)) :
    pairs.eval (GMP.encode G) = (m,[.load,.assign,.arithmetic]) := by
  have first := congrArg Prod.fst ((pairs_run _).trans (numPairs_encode G))
  exact Prod.ext first rfl

theorem Renaming.scans (g : Renaming e G H) (up : Bool) :
    ∃ u t E, Aligned e G H u t ∧
      (SpanCheck.select up).eval (GMP.encode G) = (u,E) ∧
      (SpanCheck.select up).eval (GMP.encode H) = (t,E) := by
  have shape (v : Bool) (x : GMP.Input) :
      (SpanCheck.select v).eval x =
        Execution.join (pairs.eval x) fun j =>
        Execution.join (beginScan.eval (x,j)) fun y =>
        repeatFrom (direction v).eval y.1.2 0 y := by
    cases v <;> simp only [SpanCheck.select,SpanCheck.ascending,sweep,Code.eval,
      beginScan,direction,Bool.false_eq_true,ite_true,ite_false,ReadView.run]
  let w : Greedy.Working := ((Greedy.start n).1,Array.replicate m false)
  have h : Aligned e G H ((GMP.encode G,m),w) ((GMP.encode H,m),w) :=
    ⟨rfl,rfl,initial e,rfl⟩
  obtain ⟨u,t,E,rel,A,B⟩ := iterate (g.each up) h (i:=0) (k:=m) (by simp)
  have z : ∃ F, beginScan.eval (GMP.encode G,m) = (((GMP.encode G,m),w),F) ∧
      beginScan.eval (GMP.encode H,m) = (((GMP.encode H,m),w),F) :=
    init (L := .fst (.fst .arg)) (M := .snd .arg)
      (x:=(GMP.encode G,m)) (y:=(GMP.encode H,m)) rfl rfl rfl rfl
  obtain ⟨F,C,D⟩ := z
  simp only [shape,pairs_log,Execution.join,C,D,A,B]
  exact ⟨u,t,_,rel,rfl,rfl⟩

theorem counting (n m : ℕ) (A B : Array ℕ) (mask : Array Bool) :
    ∃ j E, count.eval ((((n,A),mask),m),0) = (((((n,A),mask),m),j),E) ∧
      count.eval ((((n,B),mask),m),0) = (((((n,B),mask),m),j),E) := by
  let s (v : Array ℕ) (j : ℕ) : Counter := ((((n,v),mask),m),j)
  have step (i j : ℕ) :
      ∃ t E, countStep.eval (i,s A j) = (s A t,E) ∧ countStep.eval (i,s B j) = (s B t,E) := by
    simp only [countStep,Code.eval,ScalarTerm.eval,Execution.join,Execution.choose,
      ReadView.run,Transfer.run,Index.run,op,pureVal,ScalarTrace.Format.access,flag,number,s]
    by_cases bit : mask[i]?.getD false = true
    · simp only [bit,ite_true]
      exact ⟨_,_,rfl,rfl⟩
    simp only [bit]
    exact ⟨_,_,rfl,rfl⟩
  have loop (k i j : ℕ) :
      ∃ t E, repeatFrom countStep.eval k i (s A j) = (s A t,E) ∧
        repeatFrom countStep.eval k i (s B j) = (s B t,E) := by
    induction k generalizing i j with
    | zero => exact ⟨_,_,rfl,rfl⟩
    | succ k ih =>
      obtain ⟨r,E,U,V⟩ := step i j
      obtain ⟨t,F,C,D⟩ := ih (i+1) r
      simp only [repeatFrom,U,V,C,D]
      exact ⟨t,_,rfl,rfl⟩
  obtain ⟨j,E,h,g⟩ := loop m 0 0
  dsimp only [s] at h g
  simp only [count,Code.eval,ReadView.run,h,g]
  exact ⟨_,_,rfl,rfl⟩

/-- The two inputs may have different arrays. For the size test only
the common vertex count and the common mask matter. -/
theorem sizeCheck (n : ℕ) (A B : Array ℕ) (mask : Array Bool) :
    ∃ b E, check.eval ((n,A),mask) = ((((n,A),mask),b),E) ∧
      check.eval ((n,B),mask) = ((((n,B),mask),b),E) := by
  obtain ⟨j,E,h,g⟩ := counting n mask.size A B mask
  simp only [check,test,Code.eval,ScalarTerm.eval,op,pureVal,Execution.join,
    ReadView.run,Transfer.run,number,h,g]
  exact ⟨_,_,rfl,rfl⟩

def SameCheck (P₀ : P GMP.Input (Answer × Bool)) (x y : GMP.Input) : Prop :=
  ∃ mask b E, P₀.eval x = (((x,mask),b),E) ∧ P₀.eval y = (((y,mask),b),E)

theorem Renaming.first (g : Renaming e G H) :
    SameCheck front (GMP.encode G) (GMP.encode H) := by
  have showScan (x : GMP.Input) :
      scan.eval x = post ((SpanCheck.select false).eval x) (fun w => (w.1.1,w.2.2)) := by
    simp only [scan,SpanCheck.select,Code.eval,Bool.false_eq_true,ite_false,
      Execution.join,post,Transfer.run]
  obtain ⟨⟨x,c,U⟩,⟨y,d,V⟩,E,rel,A,B⟩ := g.scans false
  change x = (GMP.encode G,m) ∧ y = (GMP.encode H,m) ∧ Twin e c d ∧ U = V at rel
  obtain ⟨rfl,rfl,_,rfl⟩ := rel
  have testPair : ∃ b F, check.eval (GMP.encode G,U) = (((GMP.encode G,U),b),F) ∧
      check.eval (GMP.encode H,U) = (((GMP.encode H,U),b),F) :=
    sizeCheck n _ _ U
  obtain ⟨b,F,C,D⟩ := testPair
  simp only [SameCheck,front,Code.eval,Execution.join,showScan,A,B,post,C,D]
  exact ⟨U,b,_,rfl,rfl⟩

theorem Renaming.probe (g : Renaming e G H) :
    Screen.probe (GMP.encode G) = Screen.probe (GMP.encode H) := by
  obtain ⟨u,b,E,A,B⟩ := g.first
  simp only [Screen.probe,observe,A,B]

private def acceptBoth (b : Bool) (p : Pair) :=
  b && decide (p.1.1 = p.1.2) && decide (p.2.1 = p.2.2)

private theorem both_test {p q : Pair} (h : Both e p q) (b : Bool) :
    acceptBoth b p = acceptBoth b q := by
  simp only [acceptBoth,h.1.1.test h.1.2,h.2.1.test h.2.2]

private def visitAux (t : T (Bool × Pair) Bool) : P (ℕ × SpanCheck.Cursor) SpanCheck.Cursor :=
  .bind (.input (.pair (.snd (.fst (.fst (.fst (.snd .arg))))) (.fst .arg)) labels) <|
  .pipe (locate (.fst (.fst (.snd (.fst (.snd (.fst .arg)))))) (.snd .arg)) <|
  .bind (.input (.pair (.snd (.snd (.fst (.fst .arg)))) (.snd .arg)) t) <|
  .value (.split (.comp .fst (.comp .fst (.comp .snd .fst))) .arg)

private theorem observation :
    ∃ t : T (Bool × Pair) Bool, SpanCheck.visit = visitAux t ∧
      ∀ b p, t.eval (b,p) = (acceptBoth b p,
        [.compare,.assign,.compare,.assign,.logic,.assign,.logic]) := by
  refine ⟨_,rfl,?_⟩
  intro b p
  rfl

def CursorRel (e : Equiv.Perm (Fin n)) (G H : Instance (Fin n) (Fin m))
    (x y : SpanCheck.Cursor) :=
  Aligned e G H x.1 y.1 ∧ x.2 = y.2

theorem Renaming.visit (g : Renaming e G H) (i : ℕ) (hi : i < m)
    (x y : SpanCheck.Cursor) (h : CursorRel e G H x y) :
    ∃ u t E, CursorRel e G H u t ∧ SpanCheck.visit.eval (i,x) = (u,E) ∧
      SpanCheck.visit.eval (i,y) = (t,E) := by
  rcases x with ⟨⟨a,u⟩,b⟩
  rcases y with ⟨⟨c,v⟩,d⟩
  change (a = (GMP.encode G,m) ∧ c = (GMP.encode H,m) ∧ Sync e u v) ∧ b = d at h
  obtain ⟨⟨rfl,rfl,rel⟩,rfl⟩ := h
  let p : Fin m := ⟨i,hi⟩
  let L : V ((ℕ × SpanCheck.Cursor) × Pair) (Array ℕ) :=
    .fst (.fst (.snd (.fst (.snd (.fst .arg)))))
  let A : SpanCheck.Cursor := (((GMP.encode G,m),u),b)
  let B : SpanCheck.Cursor := (((GMP.encode H,m),v),b)
  have par : Parents e (L.run ((i,A),GMP.Reduction.ArrayCode.raw G p)) (L.run ((i,B),GMP.Reduction.ArrayCode.raw H p)) := rel.1.parent
  obtain ⟨r,s,E,R,U,V⟩ := par.locate (p := .snd .arg) (g.raw p)
  obtain ⟨t,W,T⟩ := observation
  have P := GMP.Screen.Names.read G p
  have Q := GMP.Screen.Names.read H p
  dsimp only [L,A,B,p] at P Q U V
  simp only [W,visitAux,Code.eval,ScalarTerm.eval,Execution.join,ReadView.run,Transfer.run,
    P,Q,U,V,T,both_test R,pureVal]
  exact ⟨(((GMP.encode G,m),u),acceptBoth b s),(((GMP.encode H,m),v),acceptBoth b s),_,
    ⟨⟨rfl,rfl,rel⟩,rfl⟩,rfl,rfl⟩

theorem Renaming.span (g : Renaming e G H) (up : Bool) :
    SameCheck (SpanCheck.front up) (GMP.encode G) (GMP.encode H) := by
  obtain ⟨x,y,E,r,A,B⟩ := g.scans up
  have init : CursorRel e G H (x,true) (y,true) := ⟨r,rfl⟩
  obtain ⟨⟨⟨l,c,U⟩,b⟩,⟨⟨k,d,V⟩,z⟩,F,s,C,D⟩ :=
    iterate g.visit init (i:=0) (k:=m) (by simp)
  change (l = (GMP.encode G,m) ∧ k = (GMP.encode H,m) ∧ Twin e c d ∧ U = V) ∧ b = z at s
  obtain ⟨⟨rfl,rfl,_,rfl⟩,rfl⟩ := s
  have lx : x.1.2 = m := congrArg Prod.snd r.1
  have ly : y.1.2 = m := congrArg Prod.snd r.2.1
  simp only [SameCheck,SpanCheck.front,SpanCheck.inspectAll,Code.eval,post,Execution.join,
    Transfer.run,ReadView.run,flag,A,B,lx,ly,C,D]
  exact ⟨U,b,_,rfl,rfl⟩

end GMP.Screen.Names


import GMP.Screen.Exact

/-!
# The ordered scalar trace under a change of vertex names

The permutation acts on the vertices. Label order, edge order and
the order of the endpoints of each edge are fixed. The argument compares
the two actual runs, including tests which do not accept the offer.
-/

namespace GMP.Screen.Names

open GMP.Execution GMP.Reduction.ArrayCode

variable {n m : ℕ} {X Y : Type} {e : Equiv.Perm (Fin n)}
  {a b : Array ℕ} {d f : Cells}

def Rel (e : Equiv.Perm (Fin n)) (x y : ℕ) : Prop :=
  ∃ v, x = v.val ∧ y = (e v).val

theorem Rel.test {x y z w : ℕ} (h : Rel e x y) (g : Rel e z w) :
    x = z ↔ y = w := by
  obtain ⟨v,rfl,rfl⟩ := h
  obtain ⟨u,rfl,rfl⟩ := g
  simp only [Fin.val_inj,Equiv.apply_eq_iff_eq]

structure Parents (e : Equiv.Perm (Fin n)) (a b : Array ℕ) : Prop where
  left : a.size = n
  right : b.size = n
  entry : ∀ u, Rel e (load a u.val) (load b (e u).val)

structure Twin (e : Equiv.Perm (Fin n)) (d f : Cells) : Prop where
  parent : Parents e d.1 f.1
  left : d.2.size = n
  right : f.2.size = n
  wt : ∀ u, load d.2 u.val = load f.2 (e u).val

theorem initial (e : Equiv.Perm (Fin n)) :
    Twin e (Greedy.start n).1 (Greedy.start n).1 := by
  have h := (Greedy.start_spec n).1
  refine ⟨⟨h.space,h.space,fun u => ⟨u,(h.root u rfl).1,(h.root (e u) rfl).1⟩⟩,
    h.width,h.width,?_⟩
  intro u
  change Greedy.weight _ u = Greedy.weight _ (e u)
  rw [(h.root u rfl).2,(h.root (e u) rfl).2,Greedy.component_id,Greedy.component_id]
  simp

theorem Twin.join (h : Twin e d f) (u v : Fin n) :
    Twin e (Greedy.attach d u.val v.val).1
      (Greedy.attach f (e u).val (e v).val).1 := by
  change Twin e (d.1.setIfInBounds u.val v.val,
      d.2.setIfInBounds v.val (load d.2 u.val + load d.2 v.val))
    (f.1.setIfInBounds (e u).val (e v).val,
      f.2.setIfInBounds (e v).val (load f.2 (e u).val + load f.2 (e v).val))
  refine ⟨⟨by simp [h.parent.left],by simp [h.parent.right],?_⟩,
    by simp [h.left],by simp [h.right],?_⟩
  · intro i
    dsimp only
    rw [load_write _ _ _ _ (by rw [h.parent.left]; exact u.isLt),
        load_write _ _ _ _ (by rw [h.parent.right]; exact (e u).isLt)]
    simp only [Fin.val_inj,Equiv.apply_eq_iff_eq]
    split
    · exact ⟨v,rfl,rfl⟩
    · exact h.parent.entry i
  · intro i
    dsimp only
    rw [load_write _ _ _ _ (by rw [h.left]; exact v.isLt),
        load_write _ _ _ _ (by rw [h.right]; exact (e v).isLt)]
    simp only [Fin.val_inj,Equiv.apply_eq_iff_eq,h.wt]

/-- The two walks stop in the same iteration. The induction also
covers a fuel limit too small to reach a root. -/
theorem Parents.walk {L : V X (Array ℕ)} {x y : X} {v w : ℕ}
    (h : Parents e (L.run x) (L.run y)) (g : Rel e v w) (fuel i : ℕ) :
    ∃ u t E, Rel e u t ∧
      stopFrom (seek L).eval fuel i (x,v) = ((x,u),E) ∧
      stopFrom (seek L).eval fuel i (y,w) = ((y,t),E) := by
  have step (z : X) (k i : ℕ) : (seek L).eval (i,z,k) =
      (((z,load (L.run z) k),decide (load (L.run z) k = k)),
        [.load,.assign,.compare,.assign]) := by
    simp only [seek,Code.eval,ScalarTerm.eval,Execution.join,ReadView.run,
      ScalarTrace.Format.access,Index.run,op,pureVal,Transfer.run,load]
    rfl
  induction fuel generalizing i v w with
  | zero => exact ⟨_,_,_,g,rfl,rfl⟩
  | succ fuel ih =>
    obtain ⟨p,rfl,rfl⟩ := g
    have eq := h.entry p
    have test := eq.test (show Rel e p.val (e p).val from ⟨p,rfl,rfl⟩)
    simp only [stopFrom,step,test]
    split
    · exact ⟨_,_,_,eq,rfl,rfl⟩
    obtain ⟨u,t,E,rel,A,B⟩ := ih eq (i+1)
    rw [A,B]
    exact ⟨_,_,_,rel,rfl,rfl⟩

theorem Parents.root {L : V X (Array ℕ)} {p : V X ℕ} {x y : X}
    (h : Parents e (L.run x) (L.run y)) (g : Rel e (p.run x) (p.run y)) :
    ∃ u t E, Rel e u t ∧
      (Screen.root L p).eval x = ((x,u),E) ∧ (Screen.root L p).eval y = ((y,t),E) := by
  have aux : Parents e ((ReadView.comp (.fst .arg) L).run (x,n))
      ((ReadView.comp (.fst .arg) L).run (y,n)) := h
  obtain ⟨u,t,E,rel,A,B⟩ := aux.walk g n 0
  simp only [Screen.root,Code.eval,ScalarTerm.eval,op,Execution.join,Transfer.run,
    ReadView.run,post,h.left,h.right,A,B]
  exact ⟨_,_,_,rel,rfl,rfl⟩

def Line (e : Equiv.Perm (Fin n)) (p q : Edge) : Prop :=
  Rel e p.1 q.1 ∧ Rel e p.2 q.2

def Both (e : Equiv.Perm (Fin n)) (p q : Pair) : Prop :=
  Line e p.1 q.1 ∧ Line e p.2 q.2

theorem Parents.endpoints {L : V X (Array ℕ)} {p : V X Edge} {x y : X}
    (h : Parents e (L.run x) (L.run y)) (g : Line e (p.run x) (p.run y)) :
    ∃ u t E, Line e u t ∧
      (Screen.endpoints L p).eval x = ((x,u),E) ∧
      (Screen.endpoints L p).eval y = ((y,t),E) := by
  obtain ⟨u,t,E,rel,A,B⟩ := h.root (p := .fst p) g.1
  have aux : Parents e ((ReadView.comp (.fst .arg) L).run (x,u))
      ((ReadView.comp (.fst .arg) L).run (y,t)) := h
  obtain ⟨a,b,F,r,C,D⟩ := aux.root (p := .comp (.fst .arg) (.snd p)) g.2
  simp only [Screen.endpoints,Code.eval,Execution.join,A,B,C,D,Transfer.run,pureVal]
  exact ⟨(u,a),(t,b),_,⟨rel,r⟩,rfl,rfl⟩

theorem Parents.locate {L : V X (Array ℕ)} {p : V X Pair} {x y : X}
    (h : Parents e (L.run x) (L.run y)) (g : Both e (p.run x) (p.run y)) :
    ∃ u t E, Both e u t ∧
      (Screen.locate L p).eval x = ((x,u),E) ∧
      (Screen.locate L p).eval y = ((y,t),E) := by
  obtain ⟨u,t,E,rel,A,B⟩ := h.endpoints (p := .fst p) g.1
  have aux : Parents e ((ReadView.comp (.fst .arg) L).run (x,u))
      ((ReadView.comp (.fst .arg) L).run (y,t)) := h
  obtain ⟨a,b,F,r,C,D⟩ := aux.endpoints (p := .comp (.fst .arg) (.snd p)) g.2
  simp only [Screen.locate,Code.eval,Execution.join,A,B,C,D,Transfer.run,pureVal]
  exact ⟨(u,a),(t,b),_,⟨rel,r⟩,rfl,rfl⟩

variable {p q : Edge} {r s : Pair}

theorem Twin.smaller (h : Twin e d f) (g : Line e p q) :
    ∃ u t E, Line e u t ∧ smaller.eval (d.2,p) = (u,E) ∧ smaller.eval (f.2,q) = (t,E) := by
  have step (w : Array ℕ) (j : Edge) :
      Screen.smaller.eval (w,j) =
      (let z : Log Edge := if decide (load w j.1 ≤ load w j.2) then (j,[]) else ((j.2,j.1),[])
       (z.1,[Event.load,.assign,.load,.assign,.compare,.guard] ++ z.2)) := by
    simp only [Screen.smaller,ScalarTerm.eval,Execution.join,op,ReadView.run,
      ScalarTrace.Format.access,Execution.choose,Index.run,pureVal,load,number]
    rfl
  have left : load d.2 p.1 = load f.2 q.1 := by
    obtain ⟨i,u,v⟩ := g.1
    rw [u,v,h.wt]
  have right : load d.2 p.2 = load f.2 q.2 := by
    obtain ⟨i,u,v⟩ := g.2
    rw [u,v,h.wt]
  rw [step,step,left,right]
  split
  · exact ⟨_,_,_,g,rfl,rfl⟩
  · exact ⟨(p.2,p.1),(q.2,q.1),_,⟨g.2,g.1⟩,rfl,rfl⟩

theorem Line.project {x y : ℕ} (h : Line e p q) (g : Rel e x y) :
    ∃ u t E, Rel e u t ∧ project.eval (p,x) = (u,E) ∧ project.eval (q,y) = (t,E) := by
  have step (j : Edge) (v : ℕ) :
      Screen.project.eval (j,v) =
      (let z : Log ℕ := if decide (v = j.1) then (j.2,[]) else (v,[])
       (z.1,[Event.compare,.guard] ++ z.2)) := by
    simp only [Screen.project,ScalarTerm.eval,Execution.choose,Index.run,op,ReadView.run,pureVal]
    rfl
  simp only [step,g.test h.1]
  split
  · exact ⟨_,_,_,h.2,rfl,rfl⟩
  · exact ⟨_,_,_,g,rfl,rfl⟩

theorem Twin.trial (h : Twin e d f) (g : Both e r s) :
    ∃ u t E, Both e u t ∧ trial.eval (d.2,r) = (u,E) ∧ trial.eval (f.2,s) = (t,E) := by
  obtain ⟨u,t,E,rel,A,B⟩ := h.smaller g.1
  obtain ⟨v,z,F,hv,C,D⟩ := rel.project g.2.1
  obtain ⟨a,b,K,ha,H,I⟩ := rel.project g.2.2
  simp only [Screen.trial,ScalarTerm.eval,Execution.join,ReadView.run,A,B,C,D,H,I]
  exact ⟨(u,v,a),(t,z,b),_,⟨rel,hv,ha⟩,rfl,rfl⟩

theorem Both.safe (h : Both e r s) : safe.eval r = safe.eval s := by
  have step (j : Pair) :
      Screen.safe.eval j =
        (!(decide (j.1.1 = j.1.2)) && !(decide (j.2.1 = j.2.2)),
          [.compare,.assign,.logic,.assign,.compare,.assign,.logic,.assign,.logic]) := by
    simp only [Screen.safe,distinct,ScalarTerm.eval,Execution.join,Index.run,op,ReadView.run]
    rfl
  simp only [step,h.1.1.test h.1.2,h.2.1.test h.2.2]

theorem eval_run (p : P X Y) (x : X) : (p.eval x).1 = (run p x).1 := rfl

theorem eval_val (p : T X Y) (x : X) : (p.eval x).1 = (val p x).1 := rfl

/-- The first write changes a parent and the second changes a size.
Eliminate the input wiring before comparing the two runs. -/
theorem written (p : Edge) (d : Cells) :
    attach.eval (p,d) =
      ((Greedy.attach d p.1 p.2).1,
       [.load,.assign,.load,.assign,.arithmetic,.assign,.store,.assign,.store,.assign]) := by
  apply Prod.ext
  · rw [eval_run,attach_run]
  · simp only [Screen.attach,Code.eval,ScalarTerm.eval,Execution.join,Index.run,op,
      pureVal,ScalarTrace.set,ScalarTrace.Format.access]
    rfl

theorem Twin.attach (h : Twin e d f) (g : Line e p q) :
    ∃ u t E, Twin e u t ∧ attach.eval (p,d) = (u,E) ∧ attach.eval (q,f) = (t,E) := by
  obtain ⟨x,U,W⟩ := g.1
  obtain ⟨y,V,Z⟩ := g.2
  rw [written,written,U,W,V,Z]
  exact ⟨_,_,_,h.join x y,rfl,rfl⟩

theorem Twin.second (h : Twin e d f) (g : Line e p q) :
    ∃ u t E, Twin e u t ∧ second.eval (p,d) = (u,E) ∧ second.eval (q,f) = (t,E) := by
  obtain ⟨a,b,E,rel,A,B⟩ := h.smaller g
  obtain ⟨u,t,F,h',C,D⟩ := h.attach rel
  simp only [Screen.second,Code.eval,ScalarTerm.eval,Execution.join,ReadView.run,
    Transfer.run,A,B,C,D]
  exact ⟨_,_,_,h',rfl,rfl⟩

theorem Twin.commit (h : Twin e d f) (g : Both e r s) :
    ∃ u t E, Twin e u t ∧ commit.eval (r,d) = (u,E) ∧ commit.eval (s,f) = (t,E) := by
  obtain ⟨a,b,E,rel,A,B⟩ := h.attach g.1
  obtain ⟨u,t,F,h',C,D⟩ := rel.second g.2
  simp only [Screen.commit,Code.eval,Execution.join,carryLeft,Transfer.run,carry,A,B,C,D]
  exact ⟨_,_,_,h',rfl,rfl⟩

theorem take (i : ℕ) (bits : Array Bool) (a : X) (p : Pair) (c : Cells) :
    accept.eval (a,i,(c,bits),p) =
      (let z := Screen.commit.eval (p,c)
       ((a,z.1,bits.setIfInBounds i true),z.2 ++ [.assign,.store,.assign])) := by
  simp only [accept,Code.eval,Execution.join,carry,ScalarTrace.set,
    ScalarTrace.Format.access,pureVal,op,Transfer.run,ReadView.run,carryRight,flag,post,List.cons_append,List.nil_append]
  rfl

def Sync (e : Equiv.Perm (Fin n)) (z z' : Greedy.Working) : Prop :=
  Twin e z.1 z'.1 ∧ z.2 = z'.2

theorem Twin.attempt (h : Twin e d f) (g : Both e r s) (x y : X) (i : ℕ) (bits : Array Bool) :
    ∃ u t E, Sync e u t ∧
      attempt.eval (x,i,(d,bits),r) = ((x,u),E) ∧
      attempt.eval (y,i,(f,bits),s) = ((y,t),E) := by
  obtain ⟨a,b,E,rel,A,B⟩ := h.commit g
  simp only [Screen.attempt,Code.eval,ScalarTerm.eval,ReadView.run,g.safe,
    Execution.choose,take,A,B]
  split
  · exact ⟨(a,bits.setIfInBounds i true),(b,bits.setIfInBounds i true),_,⟨rel,rfl⟩,rfl,rfl⟩
  · exact ⟨(d,bits),(f,bits),_,⟨h,rfl⟩,rfl,rfl⟩

variable {G H : Instance (Fin n) (Fin m)}

def Renaming (e : Equiv.Perm (Fin n)) (G H : Instance (Fin n) (Fin m)) : Prop :=
  ∀ i, H.edge i = Prod.map e e (G.edge i)

theorem Renaming.raw (g : Renaming e G H) (p : Fin m) :
    Both e (raw G p) (raw H p) := by
  simp only [GMP.Reduction.ArrayCode.raw,pairIndex,edgeIndex,g (p,false),g (p,true),Prod.map]
  exact ⟨⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩,⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩⟩

theorem read (G : Instance (Fin n) (Fin m)) (p : Fin m) :
    labels.eval ((GMP.encode G).2,p.val) = (raw G p,(labels.eval (#[],0)).2) := by
  apply Prod.ext
  · rw [eval_val,labels_run,readPair_eq]
  · simp only [labels,edge,ScalarTerm.eval,Execution.join,op,pureVal,
      ScalarTrace.Format.access,Index.run]

theorem chargedOffer (tab : V X (Array ℕ)) (i : ℕ) (x : X) (z : Greedy.Working) :
    (offer tab).eval (i,x,z) =
      let L : V ((ℕ × X × Greedy.Working) × Pair) (Array ℕ) :=
        .fst (.fst (.snd (.snd (.fst .arg))))
      Execution.join (labels.eval (tab.run x,i)) fun p =>
      Execution.join ((locate L (.snd .arg)).eval ((i,x,z),p)) fun w =>
      Execution.join (trial.eval (w.1.1.2.2.1.2,w.2)) fun s =>
      attempt.eval (w.1.1.2.1,w.1.1.1,w.1.1.2.2,s) := by
  simp only [offer,Code.eval,ScalarTerm.eval,ReadView.run]
  rfl

theorem Sync.offer (g : Renaming e G H) (p : Fin m) {z z' : Greedy.Working}
    (h : Sync e z z') (tab : V X (Array ℕ)) (x y : X)
    (hx : tab.run x = (GMP.encode G).2) (hy : tab.run y = (GMP.encode H).2) :
    ∃ u t E, Sync e u t ∧
      (offer tab).eval (p.val,x,z) = ((x,u),E) ∧
      (offer tab).eval (p.val,y,z') = ((y,t),E) := by
  rcases z with ⟨d,B⟩
  rcases z' with ⟨f,C⟩
  obtain ⟨twin,rfl⟩ := h
  let L : V ((ℕ × X × Greedy.Working) × Pair) (Array ℕ) :=
    .fst (.fst (.snd (.snd (.fst .arg))))
  let a := ((p.val,x,d,B),raw G p)
  let b := ((p.val,y,f,B),raw H p)
  have par : Parents e (L.run a) (L.run b) := twin.parent
  obtain ⟨r,s,E,match1,U,W⟩ := par.locate (p := .snd .arg) (g.raw p)
  obtain ⟨l,k,F,match2,A,B'⟩ := twin.trial match1
  obtain ⟨u,t,J,match3,D,I⟩ := twin.attempt match2 x y p.val B
  dsimp only [L,a,b] at U W
  simp only [chargedOffer,hx,hy,GMP.Screen.Names.read,Execution.join,U,W,A,B',D,I]
  exact ⟨_,_,_,match3,rfl,rfl⟩

/-- Any finite prefix of a loop respects a relation preserved by one
iteration with identical events. -/
theorem iterate {p : P (ℕ × X) X} {R : X → X → Prop}
    (step : ∀ i, i < m → ∀ x y, R x y →
      ∃ u t E, R u t ∧ p.eval (i,x) = (u,E) ∧ p.eval (i,y) = (t,E))
    {x y : X} (h : R x y) {k i : ℕ} (bound : i+k ≤ m) :
    ∃ u t E, R u t ∧ repeatFrom p.eval k i x = (u,E) ∧
      repeatFrom p.eval k i y = (t,E) := by
  induction k generalizing i x y with
  | zero => exact ⟨_,_,_,h,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b,E,h',A,B⟩ := step i (by omega) x y h
    obtain ⟨u,t,F,rel,C,D⟩ := ih h' (i:=i+1) (by omega)
    simp only [repeatFrom,A,B,C,D]
    exact ⟨u,t,_,rel,rfl,rfl⟩

theorem init {L M : V X ℕ} {x y : X}
    (h : L.run x = n) (g : L.run y = n) (a : M.run x = m) (b : M.run y = m) :
    ∃ E, (start L M).eval x = ((x,(Greedy.start n).1,Array.replicate m false),E) ∧
      (start L M).eval y = ((y,(Greedy.start n).1,Array.replicate m false),E) := by
  have out (z : X) (v : L.run z = n) (t : M.run z = m) :
      ((start L M).eval z).1 = (z,(Greedy.start n).1,Array.replicate m false) := by
    rw [eval_run,start_run,v,t]
    rfl
  refine ⟨_,Prod.ext (out x h a) rfl,Prod.ext (out y g b) ?_⟩
  have loop (j i : ℕ) (c : Array ℕ) :
      ∃ d E, repeatFrom initStep.eval j i (x,c) = ((x,d),E) ∧
        repeatFrom initStep.eval j i (y,c) = ((y,d),E) := by
    induction j generalizing i c with
    | zero => exact ⟨_,_,rfl,rfl⟩
    | succ j ih =>
      have put (z : X) : initStep.eval (i,z,c) =
          ((z,c.setIfInBounds i i),[.assign,.store]) := rfl
      obtain ⟨d,E,A,B⟩ := ih (i+1) (c.setIfInBounds i i)
      simp only [repeatFrom,put,A,B]
      exact ⟨d,_,rfl,rfl⟩
  obtain ⟨d,E,A,B⟩ := loop n 0 (ScalarTrace.fillCells (.index (F := K)) 0 n).1
  simp only [start,forest,parents,Code.eval,Execution.join,post,ReadView.run,number,flag,
    Transfer.run,pureVal,h,g,a,b,A,B]

end GMP.Screen.Names


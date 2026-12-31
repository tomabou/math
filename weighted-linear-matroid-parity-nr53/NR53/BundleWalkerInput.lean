import NR53.BundleActionStep
import NR53.Guard

/-! Uniform charge for a rank that releases a part, including the observed physical return values. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}

set_option maxHeartbeats 1500000 in
theorem expire_code (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Act F) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} (u : c.Place) (i : Fin n), w.guide.active i → u.N = c.ρ i →
      w.opening (w.parts.ofAxis i) → Cross u i C (p.run (u.input i)) := by
  obtain ⟨p,C,pos,prog⟩ := expiry_program F
  refine ⟨p,C,pos,?_⟩
  intro n U H _ D R x P w c u i a h o
  have q := Place.at h
  have b := prog w c.docket (s:=u.s) c.supply_ok c.ranked c.schedule c.inj a o c.timed c.notices c.file c.valid
    c.grid c.high c.roster u.organized u.indexed u.stamps c.rule u.memo u.peak c.outline q u.space
  obtain ⟨v,T,nm,k,t,j,e,pr,bill,len,done,d₀,k₀,fixed,space,slots,reach,s₀,p₀,ns,time⟩ := b
  let y := p.run (u.input i)
  let z : c.Place := ⟨c.ρ i+1,v,u.b+k,T,nm,y.1.1,y.1.2,c.cutoff i a,done,
    fixed.1.trans u.height,fixed.2.1.trans u.labels,space,d₀,k₀,s₀,
    slots.trans ((Nat.add_le_add_right u.allocated_le _).trans_eq (Nat.add_assoc ..)),
    u.support.trans reach⟩
  let m := bucketFee x n c.β c.ranks u.s.1.2.1 (c.ρ i)
  refine ⟨z,rfl,rfl,t,e,j,m,⟨open_play a h pr,?_,p₀,?_,len,⟨_,Process.chain w pr⟩,reach,ns.mono (Nat.le_succ _)⟩,?_⟩
  · rw [h]
    exact bill
  · unfold Place.fee
    rw [h]
    exact frontFee_next reach _ _ _ _
  · rw [u.height] at time
    exact time

/-! At a surviving rank the same interface derives the ordinary wake and charges the scalar cursor update. -/
set_option maxHeartbeats 1500000 in
theorem preserve_code (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Act F) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} (u : c.Place) (i : Fin n), w.guide.active i → u.N = c.ρ i →
      ¬w.opening (w.parts.ofAxis i) → Cross u i C (p.run (u.input i)) := by
  obtain ⟨p,C,pos,prog⟩ := indexed_program F
  obtain ⟨z,K,out⟩ := shut_code p
  refine ⟨z,C+K,by omega,?_⟩
  intro n U H _ D R x P w c u i a h o
  have q := Place.at h
  have b := prog w c.docket (s:=u.s) c.supply_ok c.ranked c.schedule c.inj a o c.notices c.file u.memo
    (u.peak.indexed w) c.timed c.valid c.grid c.high (c.roster.together w c.valid)
    u.organized u.indexed q u.space
  obtain ⟨v,d,T,nm,l,k,t,j,r,pr,bill,done,k₀,fixed,space,slots,time⟩ := b
  let src := u.input i
  let y := p.run src.1
  have reach := pr.evolves w
  have st := w.processed_stamps pr c.ranked c.schedule u.stamps q.stop
  have cnt : u.s.1.1.1.1.2.1.2+k ≤ c.tree.1.2+(u.b+l+k) := by
    have := u.allocated_le
    omega
  let z' : c.Place := ⟨c.ρ i+1,d,u.b+l+k,T,nm,y.1,pullBack u.s.2 y.1.2 u.ptr,
    c.cutoff i a,done,fixed.1.trans u.height,fixed.2.1.trans u.labels,space,pr.organized,k₀,st.1,
    slots.trans cnt,u.support.trans reach⟩
  obtain ⟨_,_,run,_⟩ := pr.logical
  have uses : w.UsesMemo c.old c.pins u.names i u.u v := by
    have r' : w.UsesMemo (oldRead u.s.1.1.2.1.1.1) u.s.1.1.2.1.1.2 u.names i u.u v := run.uses
    rw [u.labels] at r'
    exact r'
  refine ⟨z',rfl,(out src).1,t,1,r,0,⟨.normal (c.cutoff i a) q.stop a o run.start uses run.first
    run.rest.history,?_,st.2.trans (Nat.le_add_right _ _),?_,by decide,
    ⟨_,run.first.trans (Process.chain w run.rest.history)⟩,reach,pr.notes⟩,?_⟩
  · rw [h]
    exact bill
  · unfold Place.fee
    rw [h,add_zero]
    exact frontFee_mono reach _ _ _ (Nat.le_succ _)
  · rw [u.height] at time
    have price : y.2 + C*z'.treeCost ≤ C*((t+2+0)*c.rate+u.treeCost) := time
    have le : (z.run src).2 ≤ K+y.2 := (out src).2.trans_eq (Nat.add_comm ..)
    apply (Nat.add_le_add_right le _).trans
    exact Bundle.prepend pos c.rate_pos price (D:=1) (by simp) (by omega)

/-! A single Boolean read and branch decides which physical action is executed. Both instructions count. -/
theorem Cross.scale {z : (Pause F × Head.Pointers) × ℕ}
    (x : Cross u i C z) (h : 0 < C) (a : C ≤ K) : Cross u i K z := by
  obtain ⟨v,r,y,t,e,j,m,c,b⟩ := x
  exact ⟨v,r,y,t,e,j,m,c,Bundle.rescale h b a⟩

def selectRank (F : Type) : Code F (Mem Bool × Bundle.RankInput F) Bool :=
  (Code.fst.pair (Code.snd.seq (Code.fst.seq (Code.fst.seq (Code.snd.seq Code.snd))))).seq Code.get

theorem selectRank_at (u : c.Place) (i : Fin n) :
    (selectRank F).run (c.flip,u.input i) = (c.flip i.val,1) := by
  simp only [selectRank,Code.run,Place.input,atRank,rankInput,priorInput,Nat.zero_add]

set_option maxHeartbeats 1500000 in
theorem action_code (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Mem Bool × Bundle.RankInput F) (Pause F × Head.Pointers)) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} (u : c.Place) (i : Fin n), w.guide.active i → u.N = c.ρ i →
      let y := p.run (c.flip,u.input i)
      ∃ t, y.2 = 2+t ∧ Cross u i C (y.1,t) := by
  obtain ⟨p,C,h,op⟩ := expire_code F
  obtain ⟨z,K,l,sv⟩ := preserve_code F
  refine ⟨.branch (selectRank F) (.seq .snd p) (.seq .snd z),C+K,by omega,?_⟩
  intro n U H _ D R x P w c u i a e
  simp only [Code.run,selectRank_at,Nat.zero_add]
  by_cases d : c.flip i.val = true
  · rw [ite_eq_left d]
    exact ⟨_,rfl,(op u i a e ((c.opens i a).mp d)).scale h (Nat.le_add_right ..)⟩
  rw [ite_eq_right d]
  exact ⟨_,rfl,(sv u i a e (mt (c.opens i a).mpr d)).scale l (Nat.le_add_left ..)⟩

/-! The current boundary is either the old sentinel or the key of the next active rank. Invert the two stored maps. -/
section
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel

def readAxis (G : OrderTree.Log.Book) (α : ℕ) := G.2.2 (G.1.1.1.2.2 α)

theorem present (_c : w.ScanEnv) (a : w.guide.active i) :
    i ∈ w.ranksIn := by classical exact mem_filter.mpr ⟨mem_univ _,a⟩

theorem readAxis_key (c : w.ScanEnv) (a : w.guide.active i) :
    readAxis c.tree (OrderTree.Log.key c.tree i) = i.val := by
  have h := c.present a
  have q := (c.file.view.file.links.forward _ (c.file.valid i h)).2
  unfold readAxis OrderTree.Log.key OrderTree.loc
  rw [q,c.file.name i h]

theorem readAxis_fixed {g : X → OrderTree.Log.Book} {p : X → ℕ}
    (h : Fixed F g) (t : Fixed F p) :
    Fixed F (fun x => readAxis (g x) (p x)) :=
  h.snd.snd.get (h.fst.fst.fst.snd.snd.get t)

/-! A fixed-size bundle of input handles, a changing pause and two scalar cursors; all flag checks are local. -/
abbrev Archive (F : Type) :=
  (Front.Data F × Manual F) × (Scope.Plate F × ℕ) × Alarm.Record × Bundle.Directory ×
    (Mem ℕ × Reserve.Index) × Mem Bool × Mem Bool
abbrev Walker (F : Type) := Archive F × (Pause F × Pointers) × ℕ

def archive (c : w.ScanEnv) : Archive F :=
  ((dropGrid c.chart,c.book),(c.plate,c.dim),c.events,c.directory,
    (c.top,c.lit),flagsAt x n,c.flip)

def Place.walk (u : c.Place) (α : ℕ) : Walker F := (c.archive,(u.s,u.ptr),α)

def track (x : Walker F) : OrderTree.Log.Book := x.1.1.2.1.1.2

def switchAt (z : Walker F) : Switch F :=
  let a := z.1.1.1
  let m := z.1.1.2
  let s := z.2.1.1
  ((m.1.1,s.1.2.2,z.2.2),(((a,m.1.2.1.2.2.2),s.1.1),s.2),z.2.1.2)

def actionAt (z : Walker F) : Mem Bool × Bundle.RankInput F :=
  let a := z.1
  let s := z.2.1.1
  let i := readAxis (track z) z.2.2
  let r := a.2.2.2
  (r.2.2.2,(((((a.1,a.2.1),a.2.2.1.1),s,i),r.1),r.2.1,r.2.2.1,z.2.1.2))

def resumeAt (z : Walker F × Pause F × Pointers) : Walker F :=
  (z.1.1,z.2,z.1.2.2+1)

abbrev JumpOut (F : Type) := (Pointers × ℕ) × Tablet F

def resumeJump (z : Walker F × JumpOut F) : Walker F :=
  let s := z.1.2.1.1
  (z.1.1,(((z.2.2,s.1.2),s.2),z.2.1.1),z.2.1.2)

theorem walk_action (u : c.Place) (a : w.guide.active i) :
    actionAt (u.walk (OrderTree.Log.key c.tree i)) = (c.flip,u.input i) := by
  simp only [actionAt,Place.walk,track,archive,book,switchManual,Docket.manualAt,readAxis_key c a]
  rfl

/-! Constant arithmetic and single-entry accesses around each jump and each action. -/
theorem through {X Y Z W : Type} {f : X → Y} {g : X × Z → W}
    (a : Fixed F f) (b : Fixed F g) (p : Code F Y Z) :
    ∃ (q : Code F X W) (K : ℕ),
      ∀ x, let u := p.run (f x)
           (q.run x).1 = g (x,u.1) ∧ (q.run x).2 ≤ u.2 + K := by
  obtain ⟨C,r,h⟩ := a
  obtain ⟨D,s,l⟩ := b
  refine ⟨(Code.id.pair (r.seq p)).seq s,C+D,?_⟩
  intro x
  simp only [Code.run,(h x).1,Nat.zero_add]
  exact ⟨(l _).1,by
    have m : (s.run (x,(p.run (f x)).1)).2 ≤ D := (l _).2
    have n : (r.run x).2 ≤ C := (h _).2
    omega⟩

theorem fixed_switch : Fixed F (switchAt (F:=F)) := by
  have a := Fixed.var (X:=Walker F) (F:=F)
  have m := a.fst.fst.snd
  have s := a.snd.fst.fst
  have v := (a.fst.fst.fst.pair m.fst.snd.fst.snd.snd.snd).pair s.fst.fst
  exact (m.fst.fst.pair (s.fst.snd.snd.pair a.snd.snd)).pair
    ((v.pair s.snd).pair a.snd.fst.snd)

theorem fixed_action : Fixed F (actionAt (F:=F)) := by
  have a := Fixed.var (X:=Walker F) (F:=F)
  have r := a.fst.snd.snd.snd
  have j := readAxis_fixed a.fst.fst.snd.fst.fst.snd a.snd.snd
  have u := ((a.fst.fst.pair a.fst.snd.fst).pair a.fst.snd.snd.fst.fst).pair
    (a.snd.fst.fst.pair j)
  exact r.snd.snd.snd.pair ((u.pair r.fst).pair
    (r.snd.fst.pair (r.snd.snd.fst.pair a.snd.fst.snd)))

theorem fixed_resume : Fixed F (resumeAt (F:=F)) :=
  Fixed.left.fst.pair (Fixed.right.pair (Fixed.left.snd.snd.inc (.num 1)))

theorem fixed_resumeJump : Fixed F (resumeJump (F:=F)) := by
  have s := Fixed.left (X:=Walker F) (Y:=JumpOut F) (F:=F)
  have p := s.snd.fst.fst
  exact s.fst.pair ((((Fixed.right.snd.pair p.fst.snd).pair p.snd).pair
    Fixed.right.fst.fst).pair Fixed.right.fst.snd)

def unfinished (z : Walker F) := decide (z.2.2 < OrderTree.Log.tail (track z))

theorem fixed_unfinished : Fixed F (unfinished (F:=F)) := by
  have z := Fixed.var (X:=Walker F) (F:=F)
  have g := z.fst.fst.snd.fst.fst.snd
  exact z.snd.snd.lt (g.fst.fst.fst.snd.fst.get (.num 0))

end

end NR53.Front.Look.ScanEnv

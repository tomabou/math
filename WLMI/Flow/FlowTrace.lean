import WLMI.Flow.FlowLimit

/-! # Initial stream and bounded consumer for a whole pipeline -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

open Model LV
variable {K X Y Z U P Q : Type} [Field K] [DecidableEq K]
  {ε ρ N l δ : ℕ}
  {seed : Bits N l → U}

namespace Top
variable (h d : ℕ)
  (o : Site K U V ε) (i : V) (ci : Build K (fun _ : U => i) 10)
  (cmd : Pull K X (Tok V))

abbrev Initial (U V : Type) := U × List V
def head (z : Initial U V) : Tok V × Initial U V :=
  match pop z.2 with
  | none => (mark h i,z)
  | some a => (ask a.1,z.1,a.2)

open Model.Build in
include ci in
def startCode : Build K (head (U:=U) h i) 100 := by
  let a : Build K (fun z : Initial U V => (mark h i,z)) 40 := by
    refine (pair (Aux.out (5+h) ((atom .fst).seq ci)) (atom .copy) |>.equal ?_).limit (by decide)
    intro z; simp [mark,edge]; omega
  let g : Build K (fun z : Initial U V × V × List V => (ask z.2.1,z.1.1,z.2.2)) 40 := by
    apply Build.limit
    · apply pair (Aux.out 0 (atom .snd).proj₁); scalar
    · decide
  refine ((Build.casesO (p:=fun z : Initial U V => pop z.2)
    (f:=fun z => (mark h i,z)) (g:=fun z a => (ask a.1,z.1,a.2))
    (uncons (atom .snd)) a g).equal ?_).limit (by decide)
  intro z; cases e : pop z.2 <;> simp [head,e]

theorem starts (u : U) (r : List V) :
    Plays (startCode h i ci).program.run (u,r) (began h i r) := by
  induction r with
  | nil => exact .push ((startCode h i ci).spec (u,[])).1 (.nil _)
  | cons v r ih =>
    rw [show began h i (v::r) = ask v::began h i r from rfl]
    exact .push ((startCode h i ci).spec (u,v::r)).1 ih

theorem initial_le (x : Initial U V) (n : ℕ) :
    spent (startCode h i ci).program.run x n ≤ n*100 := by
  induction n generalizing x with
  | zero => simp [spent]
  | succ n ih =>
    rw [spent,Nat.succ_mul]
    have k := ih ((startCode h i ci).program.run x).1.2
    have := ((startCode h i ci).spec x).2
    omega

abbrev Out (U X V : Type) := U × X × List (Tok V)
abbrev Now (U X V : Type) := Out U X V × Tok V × X

def signal (z : Now U X V) : Bool :=
  if 5+h ≤ z.2.1.1 then true else if z.2.1.1 = 1 then o.test (z.1.1,z.2.1.2) else false
def log (e : Tok V) (r : List (Tok V)) := if e.1 ≤ 2 then e :: r else r

def collect (z : Now U X V) : Out U X V ⊕ List (Tok V) :=
  let v := log z.2.1 z.1.2.2
  if signal h o z then .inr v else .inl (z.1.1,z.2.2,v)

open Model.Build in
def collectCode : Build K (collect (X:=X) h o) (cheap ε) := by
  let store : Build K (fun z : Now U X V => log z.2.1 z.1.2.2) 80 := by
    apply Build.limit
    · apply Build.cond (natLE (atom .snd).proj₁.proj₁ (natural 2))
      · exact push (atom .snd).proj₁ (atom .fst).proj₂.proj₂
      · exact (atom .fst).proj₂.proj₂
    · decide
  apply Build.limit
  · apply Build.branch (p:=signal h o)
    · apply Build.cond (natLE (natural (5+h)) (atom .snd).proj₁.proj₁) (atom .yes)
      apply Build.cond (nEq (atom .snd).proj₁.proj₁ (natural 1))
      · apply Build.seq (q:=o.code) (f:=fun z : Now U X V => (z.1.1,z.2.1.2)); scalar
      · exact atom .no
    · exact Build.right store
    · exact Build.left (pair (atom .fst).proj₁ (pair (atom .snd).proj₂ store))
  · unfold cheap; omega

open Model.Build in
def consumeCode : Meter K (fun z : (U×X) × Out U X V => collect h o (z.2,(cmd.run z.2.2.1).1))
    (fun z => (cmd.run z.2.2.1).2 + cheap ε + 20) := by
  apply (((atom .snd).meter.pair ((atom .snd).proj₂.proj₁.meter.seq
     (exactMeter cmd))).seq (collectCode h o).meter).weaken
  intro z; omega

def drain : Cmd K (U × X) (Option (List (Tok V))) :=
  .repeatUntil d (.pair (.atom .fst) (.pair (.atom .snd) (.atom .emptyList)))
    (consumeCode h o cmd).program

def finish (r : Option (List (Tok V))) := (r.getD []).reverse

open Model.Build in
def endCode : Meter K (finish (V:=V)) (fun r => 50+50*(r.getD []).length) := by
  let g : Meter K (fun z : List (Tok V) × List (Tok V) => z.1.reverse ++ z.2)
      (fun z => 6+z.1.length*(2+12+3)) :=
    Meter.unwind (a:=12) (f:=fun s t : List (Tok V) => s.reverse ++ t) (h:=fun e _ l => e::l) (fun _ => rfl) (by intros; simp)
      ((push (atom .fst) (atom .snd).proj₂).limit (b:=12) (by decide))
  refine (((pair (Build.getD (atom .copy) (atom .emptyList)) (atom .emptyList)).meter.seq g).equal ?_).weaken ?_
  · intro z; simp [finish]
  · intro z; dsimp only; omega

def consume := (drain h d o cmd).seq endCode.program

end Top
end WLMI.Flow
end

/-! # Exact return prefix and cost of the consumer -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

open Model LV
variable {K X Y Z U P Q : Type} [Field K] [DecidableEq K]
  {ε ρ N l δ : ℕ}
  {seed : Bits N l → U}

namespace Top
variable (h d : ℕ)
  (o : Site K U V ε) (i : V) (ci : Build K (fun _ : U => i) 10)
  (cmd : Pull K X (Tok V))

variable {h d o} {W : Finset V} {x : X}

theorem log_eq (e : Tok V) (p q : List (Tok V)) :
    (visible (e::p)).reverse ++ q = (visible p).reverse ++ log e q := by
  by_cases hx : e.1 ≤ 2
  · simp [log,hx,visible_cons,show e.1 < 3 by omega]
  · simp [log,hx,visible_cons,show ¬e.1 < 3 by omega]

theorem signal_eq (g : o.At seed W) (w : Bits N l) (e : Tok V)
    (x y : X) (r : List (Tok V)) :
    signal h o ((seed w,x,r),e,y) = true ↔ done W h e := by
  by_cases a : 5+h ≤ e.1
  · simp [signal,done,a]
  · by_cases b : e.1 = 1 <;> simp [signal,done,win,a,b,g w e.2,or_comm]

theorem scan (g : o.At seed W) (w : Bits N l) (v : U × X)
    (k : Cut (done W h) p q) (l : Capped h p) (hp : q.length ≤ d)
    (f : Plays cmd.run x p) (r : List (Tok V)) :
    let m := loopRun (fun s => (consumeCode h o cmd).program.run (v,s)) d (seed w,x,r)
    m.1 = some ((visible q).reverse ++ r) ∧
      m.2 ≤ spent cmd.run x q.length + (cheap ε+30)*q.length + 1 := by
  induction k generalizing r d x with
  | nil => cases l
  | @last e p a =>
    cases d with
    | zero => simp at hp
    | succ d =>
      obtain ⟨c,t⟩ := (consumeCode h o cmd).spec (v,seed w,x,r)
      dsimp only at t
      have m := (signal_eq g w e x (cmd.run x).1.2 r).mpr a
      rw [← f.start.1] at m
      simp only [loopRun,addCost,c,collect,f.start.1,ite_eq_left m,log_eq,visible_nil,
        reverse_nil,List.nil_append,length_cons,length_nil,spent]
      exact ⟨trivial,by omega⟩
  | @more e p q a k ih =>
    cases d with
    | zero => simp at hp
    | succ d =>
      rcases l.head with ⟨_,u⟩|l
      · exact (a (.inr u)).elim
      obtain ⟨c,t⟩ := (consumeCode h o cmd).spec (v,seed w,x,r)
      dsimp only at t
      have m := mt (signal_eq g w e x (cmd.run x).1.2 r).mp a
      obtain ⟨z,u⟩ := ih l (Nat.le_of_succ_le_succ hp) f.start.2 (log e r)
      rw [← f.start.1] at m
      simp only [loopRun,addCost,c,collect,f.start.1,ite_eq_right m,log_eq,
        length_cons,spent,Nat.mul_succ]
      exact ⟨z,by omega⟩

theorem read_ok (g : o.At seed W) (w : Bits N l)
    (k : Cut (done W h) p q) (l : Capped h p) (hp : q.length ≤ d)
    (f : Plays cmd.run x p) :
    ((consume h d o cmd).run (seed w,x)).1 = visible q ∧
    ((consume h d o cmd).run (seed w,x)).2 ≤
      spent cmd.run x q.length + Batch.overhead ε*(q.length+1) := by
  obtain ⟨a,b⟩ := scan cmd g w (seed w,x) k l hp f []
  simp only [List.append_nil] at a
  have j : ((drain h d o cmd).run (seed w,x)).1 = some (visible q).reverse ∧
      ((drain h d o cmd).run (seed w,x)).2 ≤
        spent cmd.run x q.length + (cheap ε+30)*q.length + 10 := by
    simp only [drain,Cmd.run,addCost,Atom.ticks]
    exact ⟨a,(Nat.add_le_add_left b _).trans (by omega)⟩
  unfold consume
  rw [Cmd.run]
  simp only [addCost,j.1]
  obtain ⟨v,u⟩ := (endCode (K:=K)).spec (some (visible q).reverse)
  have hv : (visible q).length ≤ q.length := List.length_filter_le ..
  refine ⟨v.trans (by simp [finish]),(Nat.add_le_add j.2 u).trans ?_⟩
  simp only [Option.getD_some,List.length_reverse,Batch.overhead,Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

end Top
end WLMI.Flow
end

/-! # Costed pipelined depth first search up to the first goal

The linear term for passive traffic is independent of the price of a
transformed row. The latter is paid only for the returned prefix and a
bounded amount of advance work.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

open Model LV
variable {K X Y Z U P Q : Type} [Field K] [DecidableEq K]
  {ε ρ N l δ : ℕ}
  {seed : Bits N l → U}

namespace Top

variable [Fintype V]
def expense (m ε h : ℕ) :=
  setup ε h+10 + limit m h * 100 + Batch.overhead ε * (limit m h+1) * (stages h+1)
def unit (ρ h : ℕ) := query ρ * (100*(h+1)^3)
def risk (m δ h : ℕ) := (limit m h+1)*δ*stages h

variable (o : Site K U V ε) (m : Line K U V ε h)
  (ci : Build K (fun _ : U => i) 10)

def priming {t : ℕ} (r : Reader K U (Initial U V) (Tok V) t) :
    Build K (fun z : Initial U V => (z.1,r.boot (z.1,z))) (t+10) := by
  open Model.Build in
    exact (pair (atom .fst) ((pair (atom .fst) (atom .copy)).seq r.start)).limit (by omega)

def pipeline : Cmd K (U × List V) (List (Tok V)) :=
  let g := m.run (startCode h i ci).program
  (priming g).program.seq (consume h (limit (Fintype.card V) h) o g.pull)

theorem read_pipeline {t : ℕ} (g : Reader K U (Initial U V) (Tok V) t)
    (o : Site K U V ε) (h d : ℕ) (z : Initial U V) :
    let p := (priming g).program.seq (consume h d o g.pull)
    let v := (consume h d o g.pull).run (z.1,g.boot (z.1,z))
    (p.run z).1 = v.1 ∧ (p.run z).2 ≤ t+10+v.2 := by
  dsimp only
  rw [Cmd.run]
  simp only [addCost,((priming g).spec z).1]
  exact ⟨trivial,Nat.add_le_add_right ((priming g).spec z).2 _⟩

variable {o m}
theorem pipeline_ok {r : List V} {W : Finset V}
    (hs : Sound m seed G univ b ρ δ (limit (Fintype.card V) h))
    (ho : o.At seed W) (hr : r.Nodup) :
    ∃ q, Sources G W r q ∧
      Likely (fun w =>
        ((pipeline o m ci).run (seed w,r)).1 = q ∧
        ((pipeline o m ci).run (seed w,r)).2 ≤
          expense (Fintype.card V) ε h + unit ρ h * (q.length+b)) (risk (Fintype.card V) δ h) := by
  obtain ⟨a,k,c,_,v⟩ := begin_ok h i r
  let f := (startCode h i ci).program
  let g := m.run f
  obtain ⟨p,hp,l⟩ := hs f (began h i r) a k c
  have n := hp.total hr
  have hc := hp.last h le_rfl c
  obtain ⟨q,t⟩ := cut hc W
  have lq := t.pre.length_le.trans n
  obtain ⟨A,hg⟩ := hp.run
  rw [v] at hg
  refine ⟨visible q,⟨_,A,hg,t.points hc (hp.one (List.prefix_refl _))⟩,?_⟩
  refine ((l n).map ?_).loosen (by unfold risk; gcongr)
  intro w s
  let z := (seed w,r)
  obtain ⟨r₀,pr⟩ := s z (starts h i ci (seed w) r)
  let x := g.boot (seed w,z)
  obtain ⟨rv,rt⟩ := read_ok g.pull (x:=x) ho w t hc lq r₀
  obtain ⟨u,hu,_,bt⟩ := pr q t.pre
  obtain ⟨pa,pb⟩ := read_pipeline g o h (limit (Fintype.card V) h) z
  refine ⟨pa.trans rv,pb.trans (Nat.add_le_add_left
    (rt.trans (Nat.add_le_add_right (bt.trans (Nat.add_le_add_right (initial_le h i ci z _) _)) _)) _)
    |>.trans ?_⟩
  have lu := hu.length_le.trans (hp.puff.length.trans n)
  have wt := hp.bound hr t.pre b
  unfold fee expense unit
  rw [Nat.mul_add (Batch.overhead ε * _) (stages h),Nat.mul_one,
    Nat.mul_assoc (query ρ) (100 * _)]
  have s₁ := Nat.mul_le_mul_left (query ρ) wt
  have s₂ := Nat.mul_le_mul_left (Batch.overhead ε) (Nat.succ_le_succ lq)
  have s₃ := Nat.mul_le_mul_right (stages h)
    (Nat.mul_le_mul_left (Batch.overhead ε) (Nat.succ_le_succ n))
  simp only [Nat.succ_eq_add_one] at s₂ s₃
  omega

end Top
end WLMI.Flow
end

/-! # Reading a certified prefix as an ordered DFS with a stack of pending calls -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

variable [Fintype V] {W : Finset V} {s : List V}

def tasks (G : V → List V) (p : List (Tok V)) : List V → List (Tok V)
  | [] => p
  | i::s => send G univ i ++ leave i :: tasks G p s

def Trace (G : V → List V) (W A : Finset V) (u p : List (Tok V)) :=
  ∃ q B, Run G univ A u q B ∧ Cut (win W) q p

theorem Trace.end_ (a : Trace G W A [] p) : p = [] := by
  obtain ⟨q,B,f,g⟩ := a
  obtain ⟨rfl,rfl⟩ := f.stop
  cases g; rfl

theorem Trace.fresh (a : Trace G W A (ask i :: u) p) (k : i ∈ A) :
    ∃ q, p = enter i :: q ∧ (i ∈ W → q = []) ∧
      (i ∉ W → Trace G W (A.erase i) (send G univ i ++ leave i :: u) q) := by
  obtain ⟨q,B,f,g⟩ := a
  have j : Run G univ (A.erase i) (frame G univ i u) q B := by
    cases f with
    | pass h _ => exact (h ⟨rfl,mem_univ _⟩).elim
    | past _ h _ => exact (h k).elim
    | take _ _ z => exact z
  obtain ⟨r,rfl,z⟩ := j.passive (by simp [live,enter])
  cases g with
  | last h => exact ⟨[],rfl,fun _ => rfl,fun n => (n h.2).elim⟩
  | more h w => exact ⟨_,rfl,fun k => (h ⟨rfl,k⟩).elim,fun _ => ⟨_,_,z,w⟩⟩

theorem Trace.exit (a : Trace G W A (tasks G u (i::s)) p) (k : front G univ A i = none) :
    ∃ q, p = leave i :: q ∧ Trace G W A (tasks G u s) q := by
  obtain ⟨q,B,f,g⟩ := a
  rw [tasks,Run.remove (front_none k) (probing _ _ _)] at f
  obtain ⟨r,rfl,z⟩ := f.passive (by simp [live,leave])
  cases g with
  | last h => simp [win,leave] at h
  | more _ w => exact ⟨_,rfl,_,_,z,w⟩

theorem Trace.step (a : Trace G W A (tasks G u (i::s)) p)
    (k : front G univ A i = some (ask j)) :
    ∃ q, p = enter j :: q ∧ (j ∈ W → q = []) ∧
      (j ∉ W → Trace G W (A.erase j) (tasks G u (j::i::s)) q) := by
  obtain ⟨q,B,f,g⟩ := a
  rw [tasks,Run.lookup k Subset.rfl] at f
  exact Trace.fresh ⟨q,B,f,g⟩ (chosen k).2

end WLMI.Flow
end

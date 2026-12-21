import WLMI.Flow.FlowIssue
import WLMI.Random.Shared

/-! # Interfaces for the streaming programs

A port is a tuple of actual commands. Its behavioral contract only
concerns fixed sets along a deterministic reference trace.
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

abbrev Pull (K X Y : Type) [Field K] [DecidableEq K] := Cmd K X (Y × X)
def exactMeter (f : Cmd K X Y) :
    Meter K (fun x => (f.run x).1) (fun x => (f.run x).2) :=
  ⟨f,fun _ => ⟨rfl,le_rfl⟩⟩

structure Reader (K U X Y : Type) [Field K] [DecidableEq K] (t : ℕ) where
  State : Type
  boot : U × X → State
  start : Build K boot t
  pull : Pull K State Y

def Reader.cap {u : ℕ} (r : Reader K U X Y t) (hu : t ≤ u) : Reader K U X Y u :=
  ⟨r.State,r.boot,r.start.limit hu,r.pull⟩

def Reader.add {u : ℕ} (r : Reader K U X Y t) (s : Reader K U r.State Z u) :
    Reader K U X Z (t+u+5) := by
  refine ⟨s.State,fun x => s.boot (x.1,r.boot x),?_,s.pull⟩
  exact (((Build.atom .fst).pair r.start).seq s.start).limit (by omega)

def cheap (ε : ℕ) := 1000+5*ε
def query (ρ : ℕ) := 1000+5*ρ

structure Site (K U V : Type) [Field K] [DecidableEq K] (ε : ℕ) where
  test : U × V → Bool
  code : Build K test ε

def Site.At (o : Site K U V ε) (seed : Bits N l → U) (S : Finset V) : Prop :=
  ∀ w v, o.test (seed w,v) = decide (v ∈ S)

structure Port (K U P V Q : Type) [Field K] [DecidableEq K] (ε ρ : ℕ) where
  site : Site K U V ε
  fresh : U → P
  new : Build K fresh ε
  alive : P × V → Bool
  check : Build K alive ρ
  drop : P × V → P
  zap : Build K drop ρ
  probe : P × V × Q → Option V
  look : Build K probe ρ

structure Tracks (o : Port K U P V Q ε ρ) (seed : Bits N l → U)
    (img : Bits N l → Finset V → P) (S I : Finset V)
    (G : V → List V) (row : V → Q) (δ : ℕ) : Prop where
  init : ∀ w, o.fresh (seed w) = img w S
  active : ∀ w A, A ⊆ S → ∀ i ∈ S, o.alive (img w A,i) = decide (i ∈ A)
  erase : ∀ w A, A ⊆ S → ∀ i ∈ A, o.drop (img w A,i) = img w (A.erase i)
  ok : ∀ A, A ⊆ S → ∀ i ∈ I,
    Likely (fun w => o.probe (img w A,i,row i) = (front G S A i).map Prod.snd) δ

def Tracked (o : Port K U P V Q ε ρ) (seed : Bits N l → U)
    (S I : Finset V) (G : V → List V) (row : V → Q) (δ : ℕ) :=
  o.site.At seed I ∧ ∃ img, Tracks o seed img S I G row δ

def Covered (cmd : Pull K X (Tok V)) (r : Reader K U X (Tok V) t)
    (seed : Bits N l → U) (G : V → List V) (S : Finset V)
    (h b R E δ d : ℕ) :=
  ∀ p : List (Tok V), Raw S p → HeightOK h p → Capped h p →
    ∃ q, Shape G S h p q ∧ (q.length ≤ d →
      Likely (fun w => ∀ x, Plays cmd.run x p →
        Plays r.pull.run (r.boot (seed w,x)) q ∧
        Billed S h b R E p q (spent cmd.run x) (spent r.pull.run (r.boot (seed w,x))))
        ((q.length+1)*δ*stages h))

namespace Aux
open Model.Build

def here (o : Site K U V ε) : Build K (fun z : U × Tok V =>
    if z.2.1 ≤ 3 then o.test (z.1,z.2.2) else false) (ε+60) := by
  apply limit
  · apply Build.cond
    · exact natLE (atom .snd).proj₁ (natural _)
    · apply Build.seq (q:=o.code) (f:=fun z : U × Tok V => (z.1,z.2.2)); scalar
    · exact atom .no
  · omega

theorem here_eq {o : Site K U V ε} (g : o.At seed S) (w : Bits N l) (e : Tok V) :
    (if e.1 ≤ 3 then o.test (seed w,e.2) else false) = decide (localAt S e) := by
  rw [g]
  by_cases h : e.1 ≤ 3
  · simp [h,localAt,show e.1 < 4 by omega]
  · simp [h,localAt,show ¬e.1 < 4 by omega]

def out (t : ℕ) {f : X → V} (a : Build K f b) :
    Build K (fun x => ((t,f x) : Tok V)) (4+b+1) := (natural _).pair a

end Aux

end WLMI.Flow
end

/-! # Leaf reader. Only a local request or a stack operation can invoke a port. -/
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

namespace Leaf
open Model.Build
variable (o : Port K U P V V ε ρ) (cmd : Pull K X (Tok V))

abbrev St (U P V X : Type) := U × P × List V × X
abbrev In (U P V X : Type) := U × P × Tok V × X
abbrev Tail (U P V X : Type) := St U P V X × V × List V

def own (z : In U P V X) :=
  if z.2.2.1.1 ≤ 3 then o.site.test (z.1,z.2.2.1.2) else false

def accept (z : In U P V X) : Tok V × St U P V X :=
  let v := z.2.2.1.2
  if o.alive (z.2.1,v) then
    (enter v,z.1,o.drop (z.2.1,v),[v],z.2.2.2)
  else (skip v,z.1,z.2.1,[],z.2.2.2)

def start (z : In U P V X) : Tok V × St U P V X :=
  if own o z then accept o z else (z.2.2.1,z.1,z.2.1,[],z.2.2.2)

def feed (z : St U P V X) : In U P V X := (z.1,z.2.1,(cmd.run z.2.2.2).1)

def popTop (z : Tail U P V X) : Tok V × St U P V X :=
  match o.probe (z.1.2.1,z.2.1,z.2.1) with
  | none => (leave z.2.1,z.1.1,z.1.2.1,z.2.2,z.1.2.2.2)
  | Option.some v => (enter v,z.1.1,o.drop (z.1.2.1,v),v::z.1.2.2.1,z.1.2.2.2)

def advance (z : St U P V X) :=
  match pop z.2.2.1 with
  | none => start o (feed cmd z)
  | Option.some t => popTop o (z,t)

def cost (z : St U P V X) :=
  cheap ε + match pop z.2.2.1 with
  | none => (cmd.run z.2.2.2).2 + if own o (feed cmd z) then query ρ else 0
  | Option.some _ => query ρ

def ownCode : Build K (own (X:=X) o) (ε+100) := by
  apply limit
  · apply Build.seq (q:=Aux.here o.site) (f:=fun z : In U P V X => (z.1,z.2.2.1))
    scalar
  · omega

def acceptCode : Build K (accept (X:=X) o) (2*ρ+200) := by
  unfold accept
  apply limit
  · apply Build.branch
    · apply Build.seq (q:=o.check) (f:=fun z : In U P V X => (z.2.1,z.2.2.1.2)); scalar
    · apply pair (Aux.out 1 (atom .snd).proj₂.proj₁.proj₂)
      apply pair (atom .fst)
      apply pair
      · apply Build.seq (q:=o.zap) (f:=fun z : In U P V X => (z.2.1,z.2.2.1.2)); scalar
      · exact pair (push (atom .snd).proj₂.proj₁.proj₂ (atom .emptyList)) (atom .snd).proj₂.proj₂
    · exact pair (Aux.out 3 (atom .snd).proj₂.proj₁.proj₂)
        (pair (atom .fst) (pair (atom .snd).proj₁ (pair (atom .emptyList) (atom .snd).proj₂.proj₂)))
  · omega

def popCode : Build K (popTop (X:=X) o) (2*ρ+300) := by
  unfold popTop
  apply limit
  · apply Build.casesO (p:=fun z : Tail U P V X => o.probe (z.1.2.1,z.2.1,z.2.1))
      (f:=fun z => (leave z.2.1,z.1.1,z.1.2.1,z.2.2,z.1.2.2.2))
      (g:=fun z v => (enter v,z.1.1,o.drop (z.1.2.1,v),v::z.1.2.2.1,z.1.2.2.2))
    · apply Build.seq (q:=o.look) (f:=fun z : Tail U P V X => (z.1.2.1,z.2.1,z.2.1))
      scalar
    · apply pair (Aux.out 2 (atom .snd).proj₁); scalar
    · apply pair (Aux.out 1 (atom .snd))
      apply pair (atom .fst).proj₁.proj₁
      apply pair
      · apply Build.seq (q:=o.zap) (f:=fun z : Tail U P V X × V => (z.1.1.2.1,z.2))
        scalar
      · exact pair (push (atom .snd) (atom .fst).proj₁.proj₂.proj₂.proj₁)
          (atom .fst).proj₁.proj₂.proj₂.proj₂
  · omega

def startCode : Meter K (start (X:=X) o)
    (fun z => ε+200+(if own o z then query ρ else 0)) := by
  let pass : Build K (fun z : In U P V X => (z.2.2.1,z.1,z.2.1,([] : List V),z.2.2.2)) 80 :=
    (pair (atom .snd).proj₂.proj₁
      (pair (atom .fst) (pair (atom .snd).proj₁ (pair (atom .emptyList) (atom .snd).proj₂.proj₂)))).limit
        (by decide)
  apply (Meter.branch (ownCode o) (acceptCode o).meter pass.meter).weaken
  intro z; dsimp only [query]; split <;> omega

def feedCode : Meter K (feed (U:=U) (P:=P) cmd)
    (fun z => 30+(cmd.run z.2.2.2).2) := by
  apply (Meter.pair (Build.atom .fst).meter
    (Meter.pair (Build.atom .snd).proj₁.meter
      ((Build.atom .snd).proj₂.proj₂.meter.seq (exactMeter cmd)))).weaken
  intro z; dsimp; omega

def readerCode : Meter K (advance o cmd) (cost o cmd) := by
  refine ((Meter.casesO (p:=fun z : St U P V X => pop z.2.2.1)
    (h:=fun z => start o (feed cmd z)) (g:=fun z t => popTop o (z,t))
    (uncons (atom .snd).proj₂.proj₁)
    ((feedCode cmd).seq (startCode o)) (popCode o).meter).equal (by intro z; cases he : pop z.2.2.1 <;> simp [advance,he])).weaken ?_
  intro z
  dsimp only [cost,cheap]
  cases pop z.2.2.1 <;> simp only [query] <;> omega

def reader : Reader K U X (Tok V) (cheap ε) := by
  refine ⟨St U P V X,fun z => (z.1,o.fresh z.1,[],z.2),?_,(readerCode o cmd).program⟩
  exact (pair (atom .fst)
    (pair ((atom .fst).seq o.new) (pair (atom .emptyList) (atom .snd)))).limit
    (by unfold cheap; omega)

theorem reader_spec (z : St U P V X) :
    ((reader o cmd).pull.run z).1 = advance o cmd z ∧
    ((reader o cmd).pull.run z).2 ≤ cost o cmd z :=
  (readerCode o cmd).spec _

end Leaf
end WLMI.Flow
end

/-! # Certified single-step simulation -/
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

variable {e' : Tok V} {held held' : List (Tok V)}
  {f : Step X Y} {g : Step Z (Tok V)} {x x' : X} {s s' : Z}
  {R E : ℕ}

def Sim (S : Finset V) (h R E : ℕ) (p q : List (Tok V)) (f : Step X Y) (x : X)
    (g : Step Z (Tok V)) (s : Z) (held : List (Tok V) := []) :=
  Plays g s q ∧ Pays h p q (spent f x) (spent g s) (localBill S R E) held

theorem Sim.done {x : X} {s : Z} : Sim S h R E [] [] f x g s :=
  ⟨.nil _,pays_nil⟩

theorem Sim.read
    (k : Sim S h R E p q f (f x).1.2 g s' held')
    (a : (g s).1 = (e',s')) (b : (g s).2 ≤ (f x).2 + (if localAt S e' then R else 0) + E)
    (he : ∀ d ≥ h, 5+d ≤ e.1 ↔ 5+d ≤ e'.1)
    (flow : ∀ T, vol T [e] ≤ vol T held' + vol T [e']) :
    Sim S h R E (e::p) (e'::q) f x g s := by
  exact ⟨.push a k.1,pays_more k.2 rfl (congrArg Prod.snd a) he
    (by simp) (by simpa using flow) b⟩

theorem Sim.emit
    (k : Sim S h R E p q f x g s' held')
    (a : (g s).1 = (e',s')) (b : (g s).2 ≤ (if localAt S e' then R else 0) + E)
    (tiny : ∀ T, vol T held ≤ 1)
    (flow : ∀ T, vol T held ≤ vol T held' + vol T [e']) :
    Sim S h R E p (e'::q) f x g s held :=
  ⟨.push a k.1,pays_extra k.2 (congrArg Prod.snd a) tiny flow b⟩

theorem Sim.grow (k : Sim S h R E p q f x g s held) {R' E' : ℕ} (hr : R ≤ R') (he : E ≤ E') :
    Sim S h R' E' p q f x g s held := by
  refine ⟨k.1,fun v hv => ?_⟩
  obtain ⟨u,hu,a,b,c,r⟩ := k.2 v hv
  refine ⟨u,hu,a,b,c,r.trans ?_⟩
  unfold localBill; gcongr

theorem vol_one (T : Finset V) (e : Tok V) : vol T [e] ≤ 1 := by
  rw [vol_cons,vol_nil]; split <;> omega

namespace Leaf
variable {o : Port K U P V V ε ρ} (cmd : Pull K X (Tok V))
    {img : Bits N l → Finset V → P} {stack : List V}

def Works (o : Port K U P V V ε ρ) (seed : Bits N l → U) (img : Bits N l → Finset V → P)
    (S A : Finset V) (stack : List V) (p q : List (Tok V)) (w : Bits N l) :=
  ∀ x, Plays cmd.run x p → Sim S 0 (query ρ) (cheap ε) p q cmd.run x
    (reader o cmd).pull.run (seed w,img w A,stack,x)

theorem read {A' : Finset V} {w : Bits N l}
    (k : Works cmd o seed img S A' stack p q w)
    (a : start o (seed w,img w A,e,x') = (e',seed w,img w A',stack,x'))
    (j : own o (seed w,img w A,e,x') = decide (localAt S e'))
    (x : X) (k' : (cmd.run x).1.2 = x')
    (h : Plays cmd.run x (e::p))
    (he : ∀ d ≥ 0, 5+d ≤ e.1 ↔ 5+d ≤ e'.1)
    (flow : ∀ T, vol T [e] ≤ vol T [e']) :
    Sim S 0 (query ρ) (cheap ε) (e::p) (e'::q) cmd.run x
      (reader o cmd).pull.run (seed w,img w A,[],x) := by
  subst x'
  have h' : (cmd.run x).1 = (e,(cmd.run x).1.2) := Prod.ext h.start.1 rfl
  obtain ⟨v,t⟩ := reader_spec o cmd (seed w,img w A,[],x)
  refine (k _ h.start.2).read (v.trans ?_) (t.trans ?_) he (by simpa using flow)
  · exact (congrArg (start o) (show feed cmd (seed w,img w A,[],x) =
       (seed w,img w A,e,(cmd.run x).1.2) from Prod.ext rfl (Prod.ext rfl h'))).trans a
  · have hh : feed cmd (seed w,img w A,[],x) = (seed w,img w A,e,(cmd.run x).1.2) :=
      Prod.ext rfl (Prod.ext rfl h')
    simp only [cost,pop,hh,j,decide_eq_true_eq]; exact le_of_eq (Nat.add_comm ..)

theorem emit {stack' : List V} {A' : Finset V} {w : Bits N l}
    (k : Works cmd o seed img S A' stack' p q w)
    (a : ∀ x : X, popTop o ((seed w,img w A,i::stack,x),i,stack)
      = (e,seed w,img w A',stack',x)) (he : localAt S e) :
    Works cmd o seed img S A (i::stack) p (e::q) w := by
  intro x h
  obtain ⟨v,t⟩ := reader_spec o cmd (seed w,img w A,i::stack,x)
  refine (k _ h).emit (v.trans (a x)) (t.trans ?_) (by simp) (by simp)
  simp only [cost,pop,ite_eq_left he]; omega

end Leaf
end WLMI.Flow
end

/-! # Probability and cost bounds at a leaf -/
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

namespace Leaf
variable {o : Port K U P V V ε ρ} (cmd : Pull K X (Tok V))
    {img : Bits N l → Finset V → P} {stack : List V}

theorem works (ho : o.site.At seed S) (m : Tracks o seed img S S G id δ)
    (a : Walk G S A stack p q) (ha : A ⊆ S) (hs : ∀ i ∈ stack, i ∈ S) :
    Likely (Works cmd o seed img S A stack p q) (q.length*δ) := by
  induction a with
  | done => exact certain fun _ _ _ => Sim.done
  | @pass A e p q g _ ih =>
    refine ((ih ha hs).map ?_).loosen (by rw [length_cons,Nat.succ_mul]; omega)
    intro w k x h
    have c : own o (seed w,img w A,e,(cmd.run x).1.2) = false := by
      simpa [own,g] using Aux.here_eq ho w e
    apply read cmd k _ _ x rfl h (fun _ _ => Iff.rfl) (fun _ => le_rfl)
    · simp [start,c]
    · simp [c,g]
  | @old A i p q g z _ ih =>
    refine ((ih ha hs).map ?_).loosen (by rw [length_cons,Nat.succ_mul]; omega)
    intro w k x h
    have c : own o (seed w,img w A,ask i,(cmd.run x).1.2) = true := by
      simp [own,ask,ho w i,g]
    apply read cmd k _ _ x rfl h (by simp [ask,skip]; intro; omega)
      (by simp [vol_cons,localAt,ask,skip])
    · rw [start,ite_eq_left c]; simp [accept,m.active w A ha i g,z,ask]
    · simp [c,g,localAt,skip]
  | @fresh A i p q g z _ ih =>
    specialize ih ((Finset.erase_subset ..).trans ha) (by simpa using g)
    refine (ih.map ?_).loosen (by rw [length_cons,Nat.succ_mul]; omega)
    intro w k x h
    have c : own o (seed w,img w A,ask i,(cmd.run x).1.2) = true := by
      simp [own,ask,ho w i,g]
    apply read cmd k _ _ x rfl h (by simp [ask,enter]; intro; omega)
      (by simp [vol_cons,localAt,ask,enter])
    · rw [start,ite_eq_left c]
      simp [accept,m.active w A ha i g,z,ask,m.erase w A ha i z]
    · simp [c,g,localAt,enter]
  | @step A i j s p q a _ ih =>
    have hi := hs _ List.mem_cons_self
    obtain ⟨hj,hj'⟩ := chosen a
    specialize ih ((Finset.erase_subset ..).trans ha) (by rw [List.forall_mem_cons]; exact ⟨hj,hs⟩)
    rw [length_cons,Nat.succ_mul]
    apply (ih.and (m.ok A ha i hi)).map
    rintro w ⟨k,g⟩
    apply emit cmd k _ ⟨by simp [enter],hj⟩
    intro x
    simp only [popTop,id] at g ⊢
    rw [g,a]; simp [ask,m.erase w A ha j hj']
  | @exit A i s p q a _ ih =>
    have hi := hs _ List.mem_cons_self
    specialize ih ha (fun _ hu => hs _ (List.mem_cons_of_mem _ hu))
    rw [length_cons,Nat.succ_mul]
    apply (ih.and (m.ok A ha i hi)).map
    rintro w ⟨k,g⟩
    apply emit cmd k _ ⟨by simp [leave],hi⟩
    intro x
    simp only [popTop,id] at g ⊢
    rw [g,a]; rfl

theorem covered {R E : ℕ} (ho : Tracked o seed S S G id δ)
    (hr : query ρ ≤ R) (he : cheap ε ≤ E) :
    Covered cmd (reader o cmd) seed G S 0 b R E δ d := by
  intro p hp _ _
  obtain ⟨q,k⟩ := walk G S S [] p hp
  refine ⟨q,k.shape,fun _ => ?_⟩
  obtain ⟨hs,img,g⟩ := ho
  have a := works cmd hs g k Subset.rfl (by simp)
  refine (a.map ?_).loosen (by rw [show stages 0 = 1 by rfl,Nat.mul_one,Nat.succ_mul]; omega)
  intro w f x hx
  have e : (reader o cmd).boot (seed w,x) = (seed w,img w S,[],x) := by
    change (seed w,o.fresh (seed w),[],x) = _
    rw [g.init]
  rw [e]
  exact ⟨(f x hx).1,bill_leaf ((f x hx).grow hr he).2⟩

end Leaf
end WLMI.Flow
end

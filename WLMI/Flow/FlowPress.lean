import WLMI.Flow.FlowChunk
import WLMI.Language.Meter

/-! # Reading the next batch up to the first barrier or local capacity -/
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

namespace Batch
open Model.Build
variable (site : Site K U V ε) (cmd : Pull K X (Tok V)) (h b d : ℕ)

abbrev Tagged (V : Type) := Tok V × Bool
abbrev Pile (V : Type) := List (Tagged V) × List V
abbrev St (U X V : Type) := U × X × ℕ × Pile V
abbrev In (U X V : Type) := St U X V × Tok V × X

def tagIt (H : Finset V) (e : Tok V) : Tagged V := (e,decide (releasing H e))
def items (H : Finset V) (p : List (Tok V)) :=
  (p.filter (fun e => releasing H e)).map Prod.snd
def save (H : Finset V) (p : List (Tok V)) (r : Pile V) : Pile V :=
  ((p.map (tagIt H)).reverse ++ r.1,(items H p).reverse ++ r.2)

theorem items_cons : items H (e::p) =
    if releasing H e then e.2 :: items H p else items H p := by
  simp only [items,List.filter_cons,decide_eq_true_eq]; split <;> rfl

theorem items_le (H : Finset V) (p : List (Tok V)) : (items H p).length ≤ vol H p := by
  induction p with
  | nil => exact le_rfl
  | cons e p ih =>
    rw [items_cons,vol_cons]
    have t : releasing H e → localAt H e := fun a => ⟨by have := a.1; omega,a.2⟩
    by_cases hh : releasing H e
    · rw [ite_eq_left hh,ite_eq_left (t hh),length_cons]; omega
    · rw [ite_eq_right hh]; omega

def pushIt (r : Pile V) (e : Tok V) (v : Bool) : Pile V :=
  ((e,v)::r.1, if v then e.2::r.2 else r.2)

theorem save_cons (H : Finset V) (e : Tok V) (p : List (Tok V)) (r : Pile V) :
    save H (e::p) r = save H p (pushIt r e (decide (releasing H e))) := by
  by_cases g : releasing H e <;> simp [save,pushIt,tagIt,items_cons,g]

def inc (z : In U X V) : ℕ :=
  z.1.2.2.1+(if (if z.2.1.1 ≤ 3 then site.test (z.1.1,z.2.1.2) else false) then 1 else 0)
def issued (z : In U X V) : Bool :=
  if z.2.1.1 = 2 then site.test (z.1.1,z.2.1.2) else false
def update (z : In U X V) : St U X V :=
  (z.1.1,z.2.2,inc site z,pushIt z.1.2.2.2 z.2.1 (issued site z))
def stop (z : In U X V) := if b ≤ inc site z then true else decide (5+h ≤ z.2.1.1)
def body (z : In U X V) : St U X V ⊕ St U X V :=
  if stop site h b z then .inr (update site z) else .inl (update site z)

def incCode : Build K (inc (X:=X) site) (ε+100) := by
  apply limit
  · apply nadd (atom .fst).proj₂.proj₂.proj₁
    apply Build.branch
    · apply Build.seq (q:=Aux.here site) (f:=fun z : In U X V => (z.1.1,z.2.1))
      scalar
    · exact atom .oneNat
    · exact atom .nzero
  · omega

def issuedCode : Build K (issued (X:=X) site) (ε+100) := by
  apply limit
  · apply Build.cond
    · exact nEq (atom .snd).proj₁.proj₁ (natural _)
    · apply Build.seq (q:=site.code) (f:=fun z : In U X V => (z.1.1,z.2.1.2)); scalar
    · exact atom .no
  · omega

def updateCode : Build K (update (X:=X) site) (3*ε+500) := by
  apply limit
  · apply pair (atom .fst).proj₁
    apply pair (atom .snd).proj₂
    apply pair (incCode site)
    apply pair
    · exact push (pair (atom .snd).proj₁ (issuedCode site)) (atom .fst).proj₂.proj₂.proj₂.proj₁
    · exact Build.branch (issuedCode site)
        (push (atom .snd).proj₁.proj₂ (atom .fst).proj₂.proj₂.proj₂.proj₂)
        (atom .fst).proj₂.proj₂.proj₂.proj₂
  · omega

def bodyCode : Build K (body (X:=X) site h b) (4*ε+800) := by
  apply limit
  · apply Build.branch (p:=stop site h b)
    apply Build.cond
    · exact natLE (natural _) (incCode site)
    · exact atom .yes
    · exact natLE (natural _) (atom .snd).proj₁.proj₁
    · exact Build.right (updateCode site)
    · exact Build.left (updateCode site)
  · omega

abbrev Gather (U X V : Type) := (U × X) × St U X V

def fetchCode : Meter K (fun z : Gather U X V => (z.2,(cmd.run z.2.2.1).1))
    (fun z => 20+(cmd.run z.2.2.1).2) := by
  apply ((atom .snd).meter.pair ((atom .snd).proj₂.proj₁.meter.seq (exactMeter cmd))).weaken
  intro z; omega

def scanCode := (fetchCode (U:=U) cmd).seq (bodyCode site h b).meter

def start (z : U × X) : St U X V := (z.1,z.2,0,[],[])

def startCode : Build K (start (U:=U) (V:=V) (X:=X)) 20 :=
  (pair (atom .fst) (pair (atom .snd) (pair (atom .nzero)
    (pair (atom .emptyList) (atom .emptyList))))).limit (by decide)

def gather : Cmd K (U × X) (Option (St U X V)) :=
  .repeatUntil d startCode.program (scanCode site cmd h b).program

end Batch
end WLMI.Flow
end

/-! # Exact cost of filling a batch, including upstream calls -/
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

namespace Batch
variable (site : Site K U V ε) (cmd : Pull K X (Tok V)) (h b d : ℕ)

variable {site h b d} {x x' : X}

theorem body_eq (hs : site.At seed H) (w : Bits N l) (e : Tok V) (x y : X)
    (t : ℕ) (r : Pile V) :
    body site h b ((seed w,x,t,r),e,y) =
      let v := (seed w,y,bump H t e,pushIt r e (decide (releasing H e)))
      if hit H h b t e then .inr v else .inl v := by
  have j : issued site ((seed w,x,t,r),e,y) = decide (releasing H e) := by
    by_cases ht : e.1 = 2 <;> simp [issued,ht,hs w e.2,releasing]
  have a : inc site ((seed w,x,t,r),e,y) = bump H t e := by
    simp only [inc,Aux.here_eq hs w,decide_eq_true_eq,bump]
  simp only [body,stop,a,update,j,hit]
  split_ifs <;> simp_all only [decide_eq_true_eq,ite_true,true_or,or_true,false_or] <;> tauto

def scanStep (v : U × X) := fun z : St U X V => (scanCode site cmd h b).program.run (v,z)

theorem scanStep_ok (hs : site.At seed H) (w : Bits N l) (v : U × X)
    (he : (cmd.run x).1 = (e,x')) (r : Pile V) (t : ℕ) :
    let k := scanStep (site:=site) cmd (h:=h) (b:=b) v (seed w,x,t,r)
    let a := (seed w,x',bump H t e,pushIt r e (decide (releasing H e)))
    k.1 = (if hit H h b t e then .inr a else .inl a) ∧
      k.2 ≤ (cmd.run x).2 + 4*ε+820 := by
  obtain ⟨f,g⟩ := (scanCode site cmd h b).spec (v,seed w,x,t,r)
  dsimp only
  refine ⟨f.trans ?_,g.trans ?_⟩
  · dsimp only
    rw [he,body_eq hs]
  · dsimp only; omega

theorem scan_ok (hs : site.At seed H) (w : Bits N l) (v : U × X) (r : Pile V)
    (k : Clip H h b t p) (hp : p.length ≤ d) (a : Segment cmd.run x p x') :
    let m := loopRun (scanStep (site:=site) cmd (h:=h) (b:=b) v) d (seed w,x,t,r)
    m.1 = some (seed w,x',t + vol H p,save H p r) ∧
    m.2 ≤ spent cmd.run x p.length + cheap ε*p.length + 1 := by
  induction k generalizing r d x x' with
  | @last t e ht z =>
    cases d with
    | zero => simp at hp
    | succ d =>
      cases a with
      | cons he f =>
        cases f
        obtain ⟨j,u⟩ := scanStep_ok cmd (h:=h) (b:=b) hs w v he r t
        simp only [loopRun,addCost,j,ite_eq_left z,save_cons,vol_cons,vol_nil,add_zero,bump,
          length_cons,length_nil,spent]
        exact ⟨by simp [save,items],by unfold cheap; omega⟩
  | @cons t e p g k ih =>
    cases d with
    | zero => simp at hp
    | succ d =>
      cases a with
      | @cons x y z e p he f =>
        have h' : (cmd.run x).1.2 = y := congrArg Prod.snd he
        obtain ⟨j,u⟩ := scanStep_ok cmd (h:=h) (b:=b) hs w v he r t
        obtain ⟨s,t'⟩ := ih (pushIt r e (decide (releasing H e))) (Nat.le_of_succ_le_succ hp) f
        simp only [loopRun,addCost,j,ite_eq_right g,save_cons,s,vol_cons,length_cons,spent,h',
          Nat.mul_succ]
        exact ⟨by simp [bump,add_assoc],by unfold cheap at *; omega⟩

theorem gather_ok (hs : site.At seed H) (w : Bits N l)
    (k : Clip H h b 0 p) (hp : p.length ≤ d) (a : Segment cmd.run x p x') :
    ((gather site cmd h b d).run (seed w,x)).1 =
      some (seed w,x',vol H p,(p.map (tagIt H)).reverse,(items H p).reverse) ∧
    ((gather site cmd h b d).run (seed w,x)).2 ≤
      spent cmd.run x p.length + cheap ε*p.length + 22 := by
  obtain ⟨r,s⟩ := scan_ok cmd hs w (seed w,x) ([],[]) k hp a
  obtain ⟨e,t⟩ := (startCode (K:=K) (V:=V)).spec (seed w,x)
  unfold gather; rw [Cmd.run]
  simp only [addCost,e,start]
  unfold scanStep at s
  simp only [save,List.append_nil,zero_add] at r s
  exact ⟨r,by omega⟩

end Batch
end WLMI.Flow
end

/-! # Array and list conversion for batch processing -/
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

namespace Batch

def pull (i : V) : List V → V × List V
  | [] => (i,[])
  | v::vs => (v,vs)

def array (b : ℕ) (z : List V × V) := produce (pull z.2) b z.1

theorem enough (s : List V) (i : V) (h : s.length ≤ b) :
    s <+: List.ofFn (array b (s,i)) := by
  unfold array
  induction b generalizing s with
  | zero => simp at h; simp [h]
  | succ b ih =>
    cases s with
    | nil => exact nil_prefix
    | cons v s =>
      rw [List.ofFn_succ]
      have g := ih s (Nat.le_of_succ_le_succ h)
      simpa [produce,pull] using g

open Model.Build in
def arrayCode (b : ℕ) : Build K (array (V:=V) b) (10+b*40) := by
  apply limit
  · apply Build.emit (g:=fun x : List V × V => pull x.2) _ (atom .fst)
    refine' (Build.casesO (p:=fun z : (List V × V) × List V => pop z.2)
      (f:=fun z => (z.1.2,([] : List V))) (g:=fun _ v => v)
      (uncons (atom .snd)) (pair (atom .fst).proj₂ (atom .emptyList)) (atom .snd)).equal _
    rintro ⟨⟨l,i⟩,s⟩; cases s <;> rfl
  · norm_num; omega

open Model.Build in
def listCode (b : ℕ) : Build K (@List.ofFn Q b) (10+b*40) := by
  refine ((Build.fold (n:=b) (g:=fun x : Fin b → Q => fun i s => x i :: s)
      (atom .emptyList)
      (push (Build.read (atom .fst) (atom .snd).proj₁) (atom .snd).proj₂)).equal ?_).limit (by omega)
  intro x
  rw [List.ofFn_eq_map]
  generalize List.finRange b = s
  induction s with
  | nil => rfl
  | cons _ _ ih => simp [ih]

abbrev Stock (V Q : Type) := List Q × List (Note V Q)

def attach (u : Tagged V) (r : Stock V Q) : Stock V Q :=
  if u.2 then (r.1.tail,(u.1,r.1.head?)::r.2) else (r.1,(u.1,none)::r.2)

def spread : List (Tagged V) → Stock V Q → Stock V Q
  | [],r => r
  | z::zs,r => spread zs (attach z r)

theorem spread_ok (row : V → Q) (p : List (Tok V)) (rs : List Q)
    (k : (items H p).map row <+: rs) (out : List (Note V Q)) :
    (spread (p.map (tagIt H)) (rs,out)).2 = (p.map (note H row)).reverse ++ out := by
  induction p generalizing rs out with
  | nil => rfl
  | cons e p ih =>
    rw [items_cons] at k
    by_cases h : releasing H e
    · rw [ite_eq_left h,List.map_cons] at k
      obtain ⟨u,rfl⟩ := k
      simp only [List.cons_append,List.map_cons,spread,attach,tagIt,h,decide_true,ite_true,
        List.head?_cons,List.tail_cons,note,reverse_cons,List.append_assoc]
      exact ih _ (prefix_append ..) _
    · rw [ite_eq_right h] at k
      simp only [List.map_cons,spread,attach,tagIt,h,decide_false,Bool.false_eq_true,ite_false,
        note,reverse_cons,List.append_assoc,singleton_append]
      exact ih _ k _

theorem spread_back (row : V → Q) (p : List (Tok V)) (rs : List Q)
    (k : (items H p).reverse.map row <+: rs) :
    (spread (p.map (tagIt H)).reverse (rs,[])).2 = p.map (note H row) := by
  have s : items H p.reverse = (items H p).reverse := by simp [items,List.filter_reverse]
  rw [← s] at k
  simpa using spread_ok row p.reverse rs k []

open Model.Build in
def attachCode : Build K (fun z : Tagged V × List (Tagged V) × Stock V Q =>
    attach z.1 z.2.2) 200 := by
  let tailCode : Build K (fun s : List Q => s.tail) 20 := by
    refine ((Build.casesO (p:=fun z : List Q => pop z) (f:=fun _ => ([] : List Q))
      (g:=fun _ x => x.2) (uncons (atom .copy)) (atom .emptyList) (atom .snd).proj₂).equal ?_).limit
      (by decide)
    intro s; cases s <;> rfl
  apply limit
  · apply Build.branch (atom .fst).proj₂
    · exact pair ((atom .snd).proj₂.proj₁.seq tailCode)
        (push (pair (atom .fst).proj₁ (headCode (atom .snd).proj₂.proj₁)) (atom .snd).proj₂.proj₂)
    · exact pair (atom .snd).proj₂.proj₁ (push (pair (atom .fst).proj₁ (atom .nil)) (atom .snd).proj₂.proj₂)
  · decide

def spreadCode : Meter K (fun z : List (Tagged V) × Stock V Q => spread z.1 z.2)
    (fun z => 6+z.1.length*(2+200+3)) :=
  Meter.unwind (h:=fun u _ s => attach u s) (fun _ => rfl) (fun _ _ _ => rfl) attachCode

end Batch
end WLMI.Flow
end

/-! # Running a certified matrix transformation on the buffered exits -/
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

namespace Batch
variable (site : Site K U V ε) (cmd : Pull K X (Tok V)) (h b d : ℕ)

structure Press (K U V Q : Type) [Field K] [DecidableEq K] (b ρ : ℕ) where
  transform : U × (Fin b → V) → (Fin b → Q)
  code : Build K transform (b*ρ)

variable {b}
def Ready (M : Press K U V Q b ρ) (seed : Bits N l → U) (row : V → Q) :=
  ∀ w f, M.transform (seed w,f) = row ∘ f

variable (M : Press K U V Q b ρ) (i : V) (ci : Build K (fun _ : U => i) 10)
abbrev Bin (U X V Q : Type) := U × X × List (Note V Q)

def bake (z : St U X V) : List Q :=
  List.ofFn (M.transform (z.1,array b (z.2.2.2.2,i)))

def fry (z : St U X V) : Bin U X V Q :=
  (z.1,z.2.1,(spread z.2.2.2.1 (bake M i z,[])).2)

open Model.Build in
include ci in
def bakeCode : Build K (bake (X:=X) M i) (b*ρ+b*80+100) := by
  apply limit
  · apply Build.seq (q:=listCode b) (f:=fun z : St U X V =>
        M.transform (z.1,array b (z.2.2.2.2,i)))
    apply Build.seq (q:=M.code) (f:=fun z : St U X V => (z.1,array b (z.2.2.2.2,i)))
    exact pair (atom .fst) ((pair (atom .snd).proj₂.proj₂.proj₂ ((atom .fst).seq ci)).seq (arrayCode b))
  · omega

open Model.Build in
include ci in
def fryCode : Meter K (fry (X:=X) M i)
    (fun z => b*ρ+b*80+200+z.2.2.2.1.length*210) := by
  let a := pair (atom .snd).proj₂.proj₂.proj₁
    (pair (bakeCode (X:=X) M i ci) (atom (.emptyList (Y:=Note V Q))))
  apply (Meter.pair (atom .fst).meter (Meter.pair (atom .snd).proj₁.meter
    ((a.meter.seq spreadCode).seq (atom .snd).meter))).weaken
  intro z
  change _ + (_ + (_ + (6 + z.2.2.2.1.length * (2+200+3)) + _) + _) + _ ≤ _
  omega

variable {M}
theorem fry_ok {row : V → Q} (k : Ready M seed row) (w : Bits N l)
    (a : vol H p ≤ b) (x : X) :
    fry M i (seed w,x,vol H p,(p.map (tagIt H)).reverse,(items H p).reverse) =
      (seed w,x,p.map (note H row)) := by
  simp only [fry,bake,k w,← List.map_ofFn]
  rw [spread_back row p _ ((enough _ i ((length_reverse ..).le.trans ((items_le _ _).trans a))).map row)]

variable (M b)
def collect (z : U × X) :=
  ((gather site cmd h b d).run z).1.getD (start z)

def waitCost (z : U × X) :=
  ((gather site cmd h b d).run z).2 + 50

open Model.Build in
def collectCode : Meter K (collect site cmd h b d) (waitCost site cmd h b d) := by
  let read := exactMeter (gather site cmd h b d)
  let un : Build K (fun z : (U×X) × Option (St U X V) => z.2.getD (start z.1)) 40 :=
    (Build.getD (atom .snd) ((atom .fst).seq startCode)).limit (by decide)
  apply (((atom .copy).meter.pair read).seq un.meter).weaken
  intro z; unfold waitCost; omega

def unload (z : Bin U X V Q) : Note V Q × Bin U X V Q :=
  match pop z.2.2 with
  | none => ((ask i,none),z)
  | some a => (a.1,z.1,z.2.1,a.2)

open Model.Build in
include ci in
def unloadCode : Build K (unload (Q:=Q) (X:=X) i (U:=U)) 100 := by
  let c : Build K (fun z : Bin U X V Q => ((ask i,(none : Option Q)),z)) 35 :=
    (pair (pair (Aux.out 0 ((atom .fst).seq ci)) (atom .nil)) (atom .copy)).limit (by decide)
  let g : Build K (fun z : Bin U X V Q × Note V Q × List (Note V Q) =>
      (z.2.1,z.1.1,z.1.2.1,z.2.2)) 45 := by apply limit; scalar; decide
  refine ((Build.casesO (p:=fun z : Bin U X V Q => pop z.2.2)
      (f:=fun z => ((ask i,none),z)) (g:=fun z a => (a.1,z.1,z.2.1,a.2))
      (uncons (atom .snd).proj₂) c g).equal ?_).limit (by decide)
  intro z; cases he : pop z.2.2 <;> simp [unload,he]

variable {b}
def advance (z : Bin U X V Q) :=
  if pop z.2.2 = none then unload i (fry M i (collect site cmd h b d (z.1,z.2.1)))
  else unload i z

def pay (z : Bin U X V Q) (ρ b : ℕ) :=
  if pop z.2.2 = none then
    let f := collect site cmd h b d (z.1,z.2.1)
    waitCost site cmd h b d (z.1,z.2.1)+b*ρ+b*80+400+f.2.2.2.1.length*210
  else 200

open Model.Build in
include ci in
def stepCode : Meter K (advance site cmd h d M i) (fun z => pay site cmd h d z ρ b) := by
  let pre : Build K (fun z : Bin U X V Q => (z.1,z.2.1)) 10 := by apply limit; scalar; decide
  let collectAll := ((pre.meter.seq (collectCode site cmd h b d)).seq
       (fryCode M i ci)).seq (unloadCode i ci).meter
  refine ((Meter.branch (Build.empty (uncons (atom .snd).proj₂)) collectAll
    (unloadCode i ci).meter).equal ?_).weaken ?_
  · intro z; simp only [advance,decide_eq_true_eq]
  · intro z; simp only [pay,decide_eq_true_eq]; split <;> omega

open Model.Build in
include ci in
def reader : Reader K U X (Note V Q) (cheap ε) :=
  ⟨Bin U X V Q,fun z => (z.1,z.2,[]),
    (pair (atom .fst) (pair (atom .snd) (atom .emptyList))).limit (by unfold cheap; omega),
    (stepCode site cmd h d M i ci).program⟩

end Batch
end WLMI.Flow
end

import WLMI.Flow.FlowReadOK

/-! # A one-token gate implementation -/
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

namespace Gate
open Model.Build
variable (o : Site K U V ε) (cmd : Pull K X (Tok V))
    (i : V) (ci : Build K (fun _ : U => i) 10) (h b : ℕ)

abbrev St (U X : Type) := U × ℕ × X
abbrev In (U V X : Type) := St U X × Tok V × X

def next (z : In U V X) : Tok V × St U X :=
  let flag := if z.2.1.1 ≤ 3 then o.test (z.1.1,z.2.1.2) else false
  (mute h z.2.1,z.1.1,z.1.2.1+(if flag then 1 else 0),z.2.2)

def advance (z : St U X) : Tok V × St U X :=
  if z.2.1 = b then (mark h i,z.1,0,z.2.2)
  else next o h (z,(cmd.run z.2.2).1)

def cost (z : St U X) (ε : ℕ) :=
  cheap ε + (if z.2.1 = b then 0 else (cmd.run z.2.2).2)

def muteCode : Build K (mute (V:=V) h) 100 := by
  refine ((Build.cond (p:=fun e : Tok V => 5 ≤ e.1)
    (natLE (natural _) (atom .fst))
    (Build.cond (p:=fun e : Tok V => e.1 ≤ 5+h) (natLE (atom .fst) (natural _))
      (Aux.out 4 (atom .snd)) (atom .copy)) (atom .copy)).equal ?_).limit (by decide)
  intro e; unfold mute; split_ifs <;> first | rfl | omega

def nextCode : Build K (next (X:=X) o h) (ε+300) := by
  apply limit
  · apply pair ((atom .snd).proj₁.seq (muteCode h))
    apply pair (atom .fst).proj₁
    apply pair
    · apply nadd (atom .fst).proj₂.proj₁
      apply Build.branch
      · apply Build.seq (q:=Aux.here o) (f:=fun z : In U V X => (z.1.1,z.2.1))
        scalar
      · exact atom .oneNat
      · exact atom .nzero
    · exact (atom .snd).proj₂
  · omega

include ci in
def readerCode : Meter K (advance o cmd i h b) (fun z => cost cmd b z ε) := by
  refine ((Meter.branch (nEq (atom .snd).proj₁ (natural b))
    (pair ((atom .fst).seq ci |>.seq (Aux.out (5+h) (atom .copy)))
      (pair (atom .fst) (pair (atom .nzero) (atom .snd).proj₂))).meter
    (((Build.atom .copy).meter.pair ((Build.atom .snd).proj₂.meter.seq (exactMeter cmd))).seq
      (nextCode o h).meter)).equal ?_).weaken ?_
  · intro z
    simp only [advance,decide_eq_true_eq]
    split
    · simp [mark,edge]; omega
    · rfl
  · intro z; simp only [cost,cheap,decide_eq_true_eq]; split <;> omega

include ci in
def reader : Reader K U X (Tok V) (cheap ε) :=
  ⟨St U X,fun x => (x.1,0,x.2),
   (pair (atom .fst) (pair (atom .nzero) (atom .snd))).limit (by unfold cheap; omega),
   (readerCode o cmd i ci h b).program⟩

variable {h b i o}
theorem works (ci : Build K (fun _ : U => i) 10) (ho : o.At seed S) (w : Bits N l)
    (a : Gated S h b i t p q) (x : X) (f : Plays cmd.run x p) :
    Sim S (h+1) 0 (cheap ε) p q cmd.run x (reader o cmd i ci h b).pull.run (seed w,t,x) := by
  induction a generalizing x with
  | nil => exact Sim.done
  | @pass t e p q ht g ih =>
    obtain ⟨v,r⟩ := (readerCode o cmd i ci h b).spec (seed w,t,x)
    refine (ih _ f.start.2).read (v.trans ?_) (r.trans ?_) (fun _ hd => mute_bar hd e) ?_
    · simp only [advance,ite_eq_right ht.ne,next,f.start.1,Aux.here_eq ho w,decide_eq_true_eq,bump]
      try rfl
    · simp only [cost,ite_eq_right ht.ne,ite_self,add_zero]; omega
    · simp only [vol_cons,mute_local,vol_nil,zero_add]; exact fun _ => le_rfl
  | add _ ih =>
    obtain ⟨v,r⟩ := (readerCode o cmd i ci h b).spec (seed w,b,x)
    refine (ih _ f).emit (v.trans ?_) (r.trans ?_) (by simp) (by simp)
    · simp [advance]; rfl
    · simp [cost]

end Gate
end WLMI.Flow
end

/-! # Issuing requests from a transformed batch, one at a time -/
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

abbrev Note (V Q : Type) := Tok V × Option Q
def note (H : Finset V) (row : V → Q) (e : Tok V) : Note V Q :=
  (e, if releasing H e then some (row e.2) else none)

namespace Emit
variable (o : Port K U P V Q ε ρ) (cmd : Pull K X (Note V Q))
open Model.Build
abbrev Pending (V Q : Type) := Option (V × Q)
abbrev St (P V Q X : Type) := P × Pending V Q × X
abbrev In (P V Q X : Type) := P × Note V Q × X

def fetch (z : St P V Q X) : In P V Q X :=
  match z.2.1 with
  | none => (z.1,(cmd.run z.2.2).1)
  | Option.some v => (z.1,(leave v.1,Option.some v.2),z.2.2)

def sendOne (z : In P V Q X) (a : Q) : Tok V × St P V Q X :=
  let i := z.2.1.1.2
  match o.probe (z.1,i,a) with
  | none => (leave i,z.1,none,z.2.2)
  | Option.some j => (ask j,o.drop (z.1,j),Option.some (i,a),z.2.2)

def step (z : In P V Q X) : Tok V × St P V Q X :=
  match z.2.1.2 with
  | none => (z.2.1.1,z.1,none,z.2.2)
  | Option.some v => sendOne o z v

def fee (z : In P V Q X) (ρ : ℕ) :=
  100 + match z.2.1.2 with | none => 0 | Option.some _ => query ρ

def pay (z : St P V Q X) :=
  100 + match z.2.1 with | none => (cmd.run z.2.2).2 | Option.some _ => 0

def sendCode : Build K (fun z : In P V Q X × Q => sendOne o z.1 z.2) (2*ρ+300) := by
  apply limit
  · unfold sendOne
    apply Build.casesO (p:=fun z : In P V Q X × Q => o.probe (z.1.1,z.1.2.1.1.2,z.2))
      (f:=fun z => (leave z.1.2.1.1.2,z.1.1,none,z.1.2.2))
      (g:=fun z j => (ask j,o.drop (z.1.1,j),Option.some (z.1.2.1.1.2,z.2),z.1.2.2))
    · apply Build.seq (q:=o.look) (f:=fun z : In P V Q X × Q => (z.1.1,z.1.2.1.1.2,z.2))
      scalar
    · apply pair (Aux.out 2 (atom .fst).proj₂.proj₁.proj₁.proj₂); scalar
    · apply pair (Aux.out 0 (atom .snd))
      apply pair
      · apply Build.seq (q:=o.zap) (f:=fun z : (In P V Q X × Q) × V => (z.1.1.1,z.2)); scalar
      · scalar
  · omega

def stepCode : Meter K (step (X:=X) o) (fun z => fee z ρ) := by
  let idle : Build K (fun z : In P V Q X => (z.2.1.1,z.1,(none : Pending V Q),z.2.2)) 60 := by
    apply limit
    · scalar
    · decide
  refine ((Meter.casesO (p:=fun z : In P V Q X => z.2.1.2)
    (h:=fun z => (z.2.1.1,z.1,none,z.2.2)) (g:=sendOne o)
    (atom .snd).proj₁.proj₂ idle.meter (sendCode o).meter).equal ?_).weaken ?_
  · intro z; cases he : z.2.1.2 <;> simp [step,he]
  · intro z; unfold fee; cases z.2.1.2 <;> simp [query]; omega

def fetchCode : Meter K (fetch (P:=P) cmd) (pay cmd) := by
  let carry : Build K (fun z : St P V Q X × (V × Q) =>
      (z.1.1,(leave z.2.1,Option.some z.2.2),z.1.2.2)) 80 := by
    apply limit
    · apply pair (atom .fst).proj₁
      apply pair
      · apply pair (Aux.out 2 (atom .snd).proj₁); scalar
      · scalar
    · decide
  refine ((Meter.casesO (p:=fun z : St P V Q X => z.2.1)
    (h:=fun z => (z.1,(cmd.run z.2.2).1))
    (g:=fun z v => (z.1,(leave v.1,Option.some v.2),z.2.2))
    (atom .snd).proj₁
    ((atom .fst).meter.pair ((atom .snd).proj₂.meter.seq (exactMeter cmd))) carry.meter).equal
      ?_).weaken ?_
  · intro z; cases he : z.2.1 <;> simp [fetch,he]
  · intro z; unfold pay; cases z.2.1 <;> simp; omega

def reader : Reader K U X (Tok V) (cheap ε) :=
  ⟨St P V Q X,fun z => (o.fresh z.1,none,z.2),
   (pair ((atom .fst).seq o.new) (pair (atom .nil) (atom .snd))).limit (by unfold cheap; omega),
   ((fetchCode cmd).seq (stepCode o)).program⟩

theorem spec (z : St P V Q X) :
    ((reader o cmd).pull.run z).1 = step o (fetch cmd z) ∧
    ((reader o cmd).pull.run z).2 ≤ pay cmd z + fee (fetch cmd z) ρ :=
  ((fetchCode cmd).seq (stepCode o)).spec z

end Emit
end WLMI.Flow
end

/-! # Soundness of the crossing enumerator -/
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

namespace Emit
variable (o : Port K U P V Q ε ρ) (cmd : Pull K X (Note V Q))

variable {o} {row : V → Q} {img : Bits N l → Finset V → P}

def Works (o : Port K U P V Q ε ρ) (row : V → Q) (img : Bits N l → Finset V → P)
    (H L A : Finset V) (p q : List (Tok V)) (h : ℕ) (w : Bits N l) :=
  (∀ x, Plays cmd.run x (p.map (note H row)) →
    Sim (H∪L) h (query ρ) (cheap ε) p q cmd.run x
      (reader o cmd).pull.run (img w A,none,x)) ∧
  (∀ i ∈ H, ∀ r, p = leave i :: r → ∀ x, Plays cmd.run x (r.map (note H row)) →
    Sim (H∪L) h (query ρ) (cheap ε) r q cmd.run x
      (reader o cmd).pull.run (img w A,some (i,row i),x) [leave i])

theorem handle {v : Pending V Q} {l₀ : List (Tok V)} {w : Bits N l}
    (hi : i ∈ H) (he : localAt (H∪L) e)
    (hs : ∀ x : X, sendOne o (img w A,(leave i,some (row i)),x) (row i) =
      (e,img w B,v,x))
    (k : ∀ x, Plays cmd.run x (p.map (note H row)) →
      Sim (H∪L) h (query ρ) (cheap ε) p q cmd.run x
        (reader o cmd).pull.run (img w B,v,x) l₀)
    (flow : ∀ T, vol T [leave i] ≤ vol T l₀ + vol T [e]) :
    Works cmd o row img H L A (leave i::p) (e::q) h w := by
  constructor
  · intro x f
    have r := f.start
    obtain ⟨a,b⟩ := spec o cmd (img w A,none,x)
    have t : fetch cmd (img w A,none,x) =
        (img w A,(leave i,some (row i)),(cmd.run x).1.2) := by
      have c : note H row (leave i) = (leave i,some (row i)) := by
        simp [note,releasing,leave,hi]
      exact Prod.ext rfl (Prod.ext (r.1.trans c) rfl)
    rw [t] at a b
    refine (k _ r.2).read (a.trans (hs _)) (b.trans ?_) ?_ flow
    · simp only [pay,fee,ite_eq_left he,cheap]; omega
    · intro d _
      have := he.1
      simp only [leave]; omega
  · intro j _ r k' x f
    have a := List.cons.inj k'
    have v : i = j := congrArg Prod.snd a.1
    subst j
    obtain rfl := a.2
    obtain ⟨g,t⟩ := spec o cmd (img w A,some (i,row i),x)
    refine (k x f).emit (g.trans (hs _)) (t.trans ?_) (fun T => vol_one ..) flow
    simp only [pay,fetch,fee,ite_eq_left he,cheap]; omega

theorem works (m : Tracks o seed img L H G row δ)
    (a : Issue G H L A p q) (ha : A ⊆ L) (h : ℕ) :
    Likely (Works cmd o row img H L A p q h) (q.length*δ) := by
  induction a with
  | nil =>
    apply certain
    intro w
    exact ⟨fun _ _ => Sim.done,by simp⟩
  | @pass A e p q g _ ih =>
    refine ((ih ha).map ?_).loosen (by rw [length_cons,Nat.succ_mul]; omega)
    intro w k
    constructor
    · intro x f
      have r := f.start
      obtain ⟨a,b⟩ := spec o cmd (img w A,none,x)
      have t : fetch cmd (img w A,none,x) =
          (img w A,(e,none),(cmd.run x).1.2) :=
        Prod.ext rfl (Prod.ext (r.1.trans (by simp [note,g])) rfl)
      rw [t] at a b
      refine (k.1 _ r.2).read (a.trans rfl) (b.trans ?_) (fun _ _ => Iff.rfl) (by simp)
      simp only [pay,fee,cheap]; omega
    · intro i hi r he
      have v := (List.cons.inj he).1
      subst e; exact (g ⟨rfl,hi⟩).elim
  | @close A i p q hi a _ ih =>
    rw [length_cons,Nat.succ_mul]
    apply ((ih ha).and (m.ok A ha i hi)).map
    rintro w ⟨k,r⟩
    apply handle cmd hi ⟨by simp [leave],mem_union_left _ hi⟩ _ k.1 (by simp)
    intro x
    rw [sendOne]
    simp only [show (leave i).2 = i from rfl,r,a]; rfl
  | @give A i j p q hi a _ ih =>
    rw [length_cons,Nat.succ_mul]
    apply ((ih ((Finset.erase_subset ..).trans ha)).and (m.ok A ha i hi)).map
    rintro w ⟨k,r⟩
    apply handle cmd hi ⟨by simp [ask],mem_union_right _ (chosen a).1⟩ _ (k.2 i hi p rfl)
      (fun _ => Nat.le_add_right ..)
    intro x
    rw [sendOne]
    simp only [show (leave i).2 = i from rfl,r,a,Option.map_some,ask,m.erase w A ha j (chosen a).2]

theorem emits {R E : ℕ} (m : Tracked o seed L H G row δ)
    (a : Issue G H L L p q) (h : ℕ) (hr : query ρ ≤ R) (he : cheap ε ≤ E) :
    Likely (fun w => ∀ x, Plays cmd.run x (p.map (note H row)) →
      Sim (H∪L) h R E p q cmd.run x
        (reader o cmd).pull.run ((reader o cmd).boot (seed w,x))) (q.length*δ) := by
  obtain ⟨_,img,g⟩ := m
  apply (works cmd g a Subset.rfl h).map
  intro w k x f
  have e : (reader o cmd).boot (seed w,x) = (img w L,none,x) := by
    change (o.fresh (seed w),none,x) = _
    rw [g.init]
  rw [e]
  exact (k.1 _ f).grow hr he

end Emit
end WLMI.Flow
end

/-! # Finite segments pulled from a reader -/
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

inductive Segment (f : Step X Y) : X → List Y → X → Prop
  | nil (x : X) : Segment f x [] x
  | cons {x x' z : X} {e : Y} {p : List Y} (r : (f x).1 = (e,x'))
      (k : Segment f x' p z) : Segment f x (e::p) z

variable {f : Step X Y} {x x' z : X} {r s : List Y}

theorem Segment.split (g : Plays f x (r++s)) : ∃ z, Segment f x r z ∧ Plays f z s := by
  induction r generalizing x with
  | nil => exact ⟨x,.nil _,g⟩
  | cons e r ih =>
    obtain ⟨a,k⟩ := g.start
    obtain ⟨z,h,hz⟩ := ih k
    exact ⟨z,.cons (Prod.ext a rfl) h,hz⟩

theorem Segment.tail (a : Segment f x r x') (k : Plays f x' s) : Plays f x (r++s) := by
  induction a with
  | nil => exact k
  | cons e _ ih => exact .push e (ih k)

theorem Segment.spend (a : Segment f x r x') (t : ℕ) :
    spent f x (r.length + t) = spent f x r.length + spent f x' t := by
  induction a with
  | nil => simp [spent]
  | @cons x x' z e p h _ ih =>
    have hx : (f x).1.2 = x' := congrArg Prod.snd h
    rw [length_cons,Nat.succ_add,spent,hx,spent,hx,ih,add_assoc]

theorem spent_le (f : Step X Y) (x : X) (k : t ≤ b) : spent f x t ≤ spent f x b := by
  induction t generalizing x b with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [spent,spent]
    exact Nat.add_le_add_left (ih _ (by omega)) _

def hit (S : Finset V) (h b t : ℕ) (e : Tok V) := b ≤ bump S t e ∨ 5+h ≤ e.1
instance : Decidable (hit S h b t e) := by unfold hit; infer_instance

inductive Clip (S : Finset V) (h b : ℕ) : ℕ → List (Tok V) → Prop
  | last {t : ℕ} {e : Tok V} (ht : t < b) (k : hit S h b t e) : Clip S h b t [e]
  | cons {t : ℕ} {e : Tok V} {p : List (Tok V)} (g : ¬hit S h b t e)
      (k : Clip S h b (bump S t e) p) : Clip S h b t (e::p)

theorem split_clip (S : Finset V) (f : Capped h p) (ht : t < b) :
    ∃ u v, p = u ++ v ∧ Clip S h b t u ∧ (v = [] ∨ Capped h v) := by
  induction f generalizing t with
  | last k => exact ⟨_,[],rfl,.last ht (.inr k),.inl rfl⟩
  | @more p e h' ih =>
    by_cases a : hit S h b t e
    · exact ⟨[e],p,rfl,.last ht a,.inr h'⟩
    · obtain ⟨u,v,rfl,k,w⟩ := ih (lt_of_not_ge (fun g => a (.inl g)))
      exact ⟨_,v,rfl,.cons a k,w⟩

theorem Clip.nonempty (g : Clip S h b t p) : p ≠ [] := by cases g <;> simp
theorem Clip.ahead (g : Clip S h b t p) (hd : d ≥ h) : prior d p = 0 := by
  induction g with
  | last => rfl
  | @cons t e p x v ih =>
    rw [prior_cons v.nonempty,ite_eq_right (fun k => x (.inr (by omega))),ih]

theorem Clip.capacity (g : Clip S h b t p) :
    t + vol S p ≤ b ∧ b ≤ t + vol S p + b * bar h p := by
  induction g with
  | @last t e ht k =>
    simp only [bar_cons,bar_nil,vol_cons,vol_nil,add_zero]
    unfold hit bump at k
    by_cases he : 5+h ≤ e.1
    · rw [ite_eq_left he,mul_one]
      split <;> omega
    · rw [ite_eq_right he,mul_zero]; split_ifs at k ⊢ <;> omega
  | @cons t e p g k ih =>
    simp only [bar_cons,vol_cons,ite_eq_right (fun a => g (.inr a)),zero_add]
    unfold bump at ih; omega

theorem Ahead.prepend (a : Ahead h p q) (h' : q ≠ []) (r : List (Tok V)) :
    Ahead h (r++p) (r++q) := by
  intro d hd
  rw [prior_append h']
  by_cases hp : p = []
  · subst p; rw [List.append_nil]; exact (prior_le ..).trans (Nat.le_add_right ..)
  rw [prior_append hp]
  exact Nat.add_le_add_left (a d hd) _

end WLMI.Flow
end

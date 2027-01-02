import NR53.BundleLapPath
import NR53.SilentSheetRoll
import NR53.BundleLapBound
import NR53.SilentTransferFinish

/-! A counted loop with two queues and only block representatives in the mutable side lists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {Z : I → Pause F} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}

section

structure Trip (F : Type) [Field F] [DecidableEq F] where
  a : Data F
  h : Splice.Settings F
  b : Directory
  table : Plate F
  dim : ℕ
  p : Tablet F
  f : LineUp F
  w : LineUp F
  len : ℕ
  bill : ℕ
  edits : ℕ
  ok : Route a b h p f w len bill edits
  num : a.2.2.1 = shine dim table
  depth : 1 ≤ h.1.2.2.2.2
  same : p.1.1.1 = lineHeight f

namespace Trip
def headOf (z : Trip F) := ((dropGrid z.a,z.h,z.b),z.table,z.dim,z.p)
def input (z : Trip F) := (headOf z,z.f)
def output (z : Trip F) := (headOf z,z.w)
def test (z : Trip F) := checking z.f
def cost (z : Trip F) := lineTime z.h z.f z.dim z.bill z.edits

def advance (x y : Trip F) (s : ℕ) :=
  headOf y = headOf x ∧ ∃ t j, Step x.a x.b x.h (touched x.a x.h x.p x.f) y.f t j ∧ lineTime x.h x.f x.dim t j = s

theorem paid :
    Paid F (fun j : Σ z : Trip F, {n : ℕ // z.len ≤ n} => (input j.1,j.2.val))
      (fun j => output j.1) (fun j => (cost j.1:ℝ)+1) := by
  refine Paid.whileCost (test:=test) (cost:=cost) advance ?_ ?_
    (fixed_checking Fixed.right) (fun _ => rfl) ?_
  · exact fun z h => Prod.ext rfl (z.ok.start h)
  · rintro ⟨z,q⟩
    obtain ⟨y,k,b,g,e,d,w,s,t,c⟩ := z.ok.next q
    refine ⟨⟨z.a,z.h,z.b,z.table,z.dim,z.p,y,z.w,z.len-1,g,e,w,z.num,z.depth,
        z.same.trans d.height.symm⟩,_,
      ⟨rfl,k,b,d,rfl⟩,d.fee _,Nat.sub_lt c Nat.one_pos,rfl,?_⟩
    dsimp only [cost]
    have add : lineTime z.h z.f z.dim k b + lineTime z.h y z.dim g e =
        lineTime z.h z.f z.dim (k+g) (b+e) := d.follow _ _ _
    rw [add,s,t]
  intro J u v c h
  have q := Paid.input (F:=F) (a:=fun j => input (u j)) (T:=fun j => (c j:ℝ))
  choose t b y l using fun i => (h i).2
  have r := paid_local y (fun i => (u i).num) q.fst.fst.fst q.fst.fst.snd.fst q.fst.fst.snd.snd q.fst.snd.snd.snd q.snd
    q.fst.snd.fst q.fst.snd.snd.fst (fun i => (u i).depth) (fun i => (u i).same)
     (fun i => (l i) ▸ le_rfl)
  exact (q.fst.pair r).congr (fun i => Prod.ext (h i).1.symm rfl)

end Trip

end

/-! Compute the iteration bound and run, retaining only physical representatives in the result. -/
set_option maxHeartbeats 850000 in
theorem paid_route
    (d : ∀ i, Route (B i) (B₀ i) (M i) (E₁ i).1.1 (E₁ i) (E₂ i) (L₁ i) (R₁ i) (R₂ i))
    (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i)) (k : ∀ i, 1 ≤ (M i).1.2.2.2.2)
    (l : ∀ i, L₁ i ≤ maxTrips (B i) (M i) (E₁ i) (N i)) :
    Paid F (fun i => parcel (B i) (B₀ i) (M i) (V i) (ℓ i) (E₁ i) (N i))
      (fun i => idlePart (E₂ i))
      (fun i => (lineTime (M i) (E₁ i) (ℓ i) (R₁ i) (R₂ i):ℝ)+1) := by
  have u := Trip.paid.pull (fun i => ⟨⟨B i,M i,B₀ i,V i,ℓ i,(E₁ i).1.1,E₁ i,E₂ i,L₁ i,R₁ i,R₂ i,
    d i,h i,k i,rfl⟩,_,l i⟩)
  let p := Fixed.var (F:=F) (X:=Parcel F)
  have r := fixed_trips (a:=fun i : Parcel F => i.1.1.1.1.1) p.fst.fst.fst.fst.snd
    p.fst.fst.snd p.fst.snd
  have v := p.fst.fst.fst
  have c := ((v.fst.fst.pair (v.fst.snd.pair p.snd)).pair
    (v.snd.fst.pair (v.snd.snd.pair p.fst.fst.snd.fst.fst))).pair p.fst.fst.snd
  have z := (c.pair r).paid (fun i => parcel (B i) (B₀ i) (M i) (V i) (ℓ i) (E₁ i) (N i))
    (T:=fun i => (lineTime (M i) (E₁ i) (ℓ i) (R₁ i) (R₂ i):ℝ)+1) (fun _ => by simp)
  exact z.seq (u.snd.fst.pair u.snd.snd.snd.snd)

/-! Only posts from the same physical loop need to be visited for moving the rank name. -/
theorem Step.labels (r : Step a b h f f' t j) :
    f'.1.1.2.1 = f.1.1.2.1 ∧ f'.1.1.1.2.1 ≤ f.1.1.1.2.1+t := by
  obtain ⟨_,_,_,_,_,m,rfl,_,l,_⟩ := r
  exact ⟨m.labels.1,m.labels.2.trans (Nat.add_le_add_left l _)⟩

theorem Route.labels (v : Route a b h p f f' l t j) :
    f'.1.1.2.1 = f.1.1.2.1 ∧ f'.1.1.1.2.1 ≤ f.1.1.1.2.1+t ∧
    lineHeight f' = lineHeight f := by
  induction v with
  | stop => exact ⟨rfl,le_rfl,rfl⟩
  | take d _ ih =>
    refine ⟨ih.1.trans d.labels.1,?_,ih.2.2.trans d.height⟩
    simpa only [Nat.add_assoc] using! ih.2.1.trans (Nat.add_le_add_right d.labels.2 _)

theorem Route.rename_fee (v : Route a b h p f f' l t j) (ℓ : ℕ) :
    (f'.1.1.1.2.1 - f.1.1.1.2.1)*access (lineHeight f') ≤ lineTime h f ℓ t j := by
  rw [v.labels.2.2]
  have e : access (lineHeight f) ≤ lineRate h f ℓ := by
    unfold lineRate perTest lengthFee lineHeight
    omega
  exact (Nat.mul_le_mul (by have := v.labels.2.1;omega) e).trans (Nat.le_add_right ..)

theorem paid_result (b : Paid F x (fun i => dropGrid (B i)) T)
    (d : Paid F x D₀ T) (y : Paid F x (fun i => idlePart (E₂ i)) T)
    (v : ∀ i, Route (B i) (B₀ i) (M i) (E₁ i).1.1 (E₁ i) (E₂ i) (L₁ i) (R₁ i) (R₂ i))
    (l : Paid F x (fun i => (E₁ i).1.1.1.2.1) T) (j : Paid F x J T)
    (h : Budget T) (c : ∀ i, (lineTime (M i) (E₁ i) (ℓ i) (R₁ i) (R₂ i):ℝ) ≤ T i) :
    Paid F x (fun i => renameOutput (B i) (D₀ i) (E₂ i) (E₁ i).1.1.1.2.1 (J i)) T := by
  have t := paid_moved (B:=B) b y.fst.fst.fst d j l h (fun i =>
    le_trans (by exact_mod_cast (v i).rename_fee (ℓ i)) (c i))
  have p := Fixed.var (F:=F) (X:=Pause F × ℕ × ℕ)
  exact (y.pair (j.pair t)).thenFixed (fixed_markName p.fst p.snd.fst p.snd.snd) h

/-! The actual elapsed time for the compressed traversal also covers locating the new name. -/
theorem paid_named
    (d : ∀ i, Route (B i) (B₀ i) (M i) (E₁ i).1.1 (E₁ i) (E₂ i) (L₁ i) (R₁ i) (R₂ i))
    (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i)) (k : ∀ i, 1 ≤ (M i).1.2.2.2.2)
    (l : ∀ i, L₁ i ≤ maxTrips (B i) (M i) (E₁ i) (N i))
    (p : Paid F x (fun i => parcel (B i) (B₀ i) (M i) (V i) (ℓ i) (E₁ i) (N i)) T)
    (u : Paid F x D₀ T) (j : Paid F x J T)
    (c : ∀ i, (lineTime (M i) (E₁ i) (ℓ i) (R₁ i) (R₂ i):ℝ)+1 ≤ T i) :
    Paid F x (fun i => renameOutput (B i) (D₀ i) (E₂ i) (E₁ i).1.1.1.2.1 (J i)) T := by
  have y := p.seq ((paid_route d h k l).mono c)
  exact paid_result (B:=B) (ℓ:=ℓ)
    p.fst.fst.fst.fst.fst u y d p.fst.fst.snd.fst.fst.fst.snd.fst
    j (fun i => le_trans (by simp) (c i)) (fun i => (le_add_of_nonneg_right zero_le_one).trans (c i))

/-! Input for an individual rank that survives, with the immutable child indices. -/
section

structure Trial (F : Type) [Field F] [DecidableEq F] where
  a : Data F
  m : Manual F
  dir : Directory
  v : Plate F
  dim : ℕ
  count : ℕ
  start : Pause F
  axis : ℕ
  out : LineUp F
  len : ℕ
  time : ℕ
  edits : ℕ
  trace : let f := unmarked a m.1.2.1 start axis
          Route a dir (priorMap m start axis) f.1.1 f out len time edits
  numerical : a.2.2.1 = shine dim v
  high : 1 ≤ m.1.2.1.2.2.2
  safe : len ≤ maxTrips a (priorMap m start axis) (unmarked a m.1.2.1 start axis) count

namespace Trial
def before (z : Trial F) := (priorInput z.a z.m z.v z.dim z.count z.start z.axis,z.dir)
def result (z : Trial F) :=
  renameOutput z.a z.m.1.2 z.out z.start.1.1.1.2.1 z.axis
def bill (z : Trial F) := priorCost z.a z.m z.start z.axis z.dim z.time z.edits
def raw (z : Trial F) := unmarked z.a z.m.1.2.1 z.start z.axis
def rules (z : Trial F) := priorMap z.m z.start z.axis

theorem first_time (z : Trial F) : (lineTime z.rules z.raw z.dim z.time z.edits:ℝ)+1 ≤ z.bill :=
  by exact_mod_cast (Nat.le_add_right (lineTime z.rules z.raw z.dim z.time z.edits + 1)
      (Front.Look.toll z.m.1.2.1.2.2.2 z.start.1.1))

end Trial

end

/-! Give the program only the parameters and the compact physical state. -/
namespace Trial

theorem seed_time (z : Trial F) : z.raw.1.1.1.2.1 = z.start.1.1.1.2.1 :=
  let r := congrArg (fun s : Strip F => s.2.1) (activate_unchanged z.a z.m.1.2.1 z.start.1.1 z.axis).1
  r

set_option maxHeartbeats 750000 in
theorem paid_input :
    Paid F (before (F:=F)) (fun z => parcel z.a z.dir z.rules z.v z.dim z.raw z.count)
      (fun z => (z.bill:ℝ)) := by
  have r (z : Trial F) := prior_floor z.a z.m z.start z.axis z.dim z.time z.edits
  have t : Budget (fun z : Trial F => (z.bill:ℝ)) := fun z => by rw [← Nat.cast_one];exact Nat.cast_le.mpr (r z).1
  have p := Fixed.var (F:=F) (X:=PriorInput F × Directory)
  have c := fixed_priorMap p.fst.fst.fst.fst.snd p.fst.snd.fst p.fst.snd.snd
  have q := Paid.input (F:=F) (a:=before (F:=F)) (T:=fun z => (z.bill:ℝ))
  have v := q.fst.fst.fst.fst
  have y := paid_unmarked (B:=a) v.fst v.snd.fst.snd.fst q.fst.snd.fst q.fst.snd.snd
    (fun z => Nat.cast_le.mpr (r z).2.1) (fun z => Nat.cast_le.mpr (r z).2.2)
  exact ((((v.fst.pair (c.paid _ t)).pair q.fst.fst.fst.snd).pair y).pair q.fst.fst.snd).pair q.snd

theorem shift_input : Paid F (before (F:=F)) (fun z => z.m.1.2) (fun z => (z.bill:ℝ)) := by
  have q := Paid.input (F:=F) (a:=before (F:=F)) (T:=fun z => (z.bill:ℝ))
  exact q.fst.fst.fst.fst.snd.fst.snd

theorem axis_input : Paid F (before (F:=F)) axis (fun z => (z.bill:ℝ)) := by
  have q := Paid.input (F:=F) (a:=before (F:=F)) (T:=fun z => (z.bill:ℝ))
  exact q.fst.snd.snd

set_option maxHeartbeats 680000 in
theorem paid : Paid F (before (F:=F)) result (fun z => (z.bill:ℝ)) := by
  have d := paid_named (F:=F) (I:=Trial F) (x:=before) (T:=fun i => (i.bill:ℝ))
    (B:=a) (B₀:=dir) (M:=rules) (E₁:=raw) (E₂:=out) (L₁:=len) (R₁:=time) (R₂:=edits)
    (V:=v) (ℓ:=dim) (N:=count) (D₀:=fun z => z.m.1.2) (J:=axis)
    trace numerical high safe paid_input shift_input axis_input first_time
  exact d.congr (fun i => by rw [i.seed_time];rfl)

end Trial

/-! A uniform program for the surviving-rank transition on lists of representatives. -/
set_option maxHeartbeats 850000 in
theorem branch_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (PriorInput F × Directory) (Pause F)) (C : ℕ),
      ∀ {a : Data F} {b : Directory} {m : Manual F} {v : Plate F} {ℓ d : ℕ} {y : Pause F} {i : ℕ}
        {f' : LineUp F} {l t j : ℕ},
      Route a b (priorMap m y i) (unmarked a m.1.2.1 y i).1.1 (unmarked a m.1.2.1 y i) f' l t j →
      a.2.2.1 = shine ℓ v → 1 ≤ m.1.2.1.2.2.2 →
      l ≤ maxTrips a (priorMap m y i) (unmarked a m.1.2.1 y i) d →
      let z := p.run (priorInput a m v ℓ d y i,b)
      z.1 = renameOutput a m.1.2 f' y.1.1.1.2.1 i ∧
      z.2 ≤ C*priorCost a m y i ℓ t j := by
  obtain ⟨p,C,e⟩ := Trial.paid (F:=F)
  refine ⟨p,C,?_⟩
  intro a b m v ℓ d y i f' l t j run n h k
  let z : Trial F := ⟨a,m,b,v,ℓ,d,y,i,f',l,t,j,run,n,h,k⟩
  exact ⟨(e z).1,by exact_mod_cast (show ((p.run z.before).2:ℝ) ≤ (C:ℝ)*z.bill from (e z).2)⟩

end NR53.Reserve.Bundle

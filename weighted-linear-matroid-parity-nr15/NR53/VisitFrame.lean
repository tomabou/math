import NR53.BloomUpdate
import NR53.SeenFlag

/-! The same pair of edits is shared between an immediate grow and
an insertion at a fork. The grid and both name arrays are returned
together and read by the following scan cell. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s t : Arena F p r N} {x y z : Vertex p r (N+1)}
  {f : UMP.HI.Fork (Vertex p r (N+1))}
variable {u : Frame F} {g : Guidebook} {d : Step2 (Vertex p r (N+1))}
  {l i : ℕ} {b : ForestData} {v : Vertex p r (N+1)}

abbrev Edit (F : Type) := ChartData F × ForestData

def addBud (u : Frame F) (x y z : ℕ) (ids : Ids) : Edit F :=
  let p := makePin u.1 (chart u).1.1 x y
  let b := bindFresh (index u) p.2.1.1 p.2.1.2 x ids
  (repaint u.1 (chart u) b p z,b)

def drawLine (u : Frame F) (x y : ℕ) (flag : Bool) : Frame F :=
  let z := mateAt u.1 y
  let ids := pairTape y z
  let e := if flag then addBud u x y z ids else (chart u,bindTo (index u) y x ids)
  (u.1,clearLine u.2.1 y z,e.1,e.2,recordGrow (shelves u) x y z)

def drawFork (u : Frame F) (x y : ℕ) (q : Arms) : Frame F :=
  let e := if q.1 = q.2.1 then addBud u q.1 (q.2.2.1.2 0) (q.2.2.2.1.2 0) q.2.2.2.2
    else (chart u,bindOld (index u) q)
  (u.1,u.2.1,e.1,e.2,distribute (index u) (shelves u) x y q)

theorem Displays.simple (q : Displays J S N s u) (cap : 2*p ≤ N) (h : workset M N s)
    (m : s.Listed x) (inp : ((cfg J S N).model (F := F)).input j = some y)
    (un : (cfg J S N).model.unseen s y = true) (k : ℕ) :
    Displays J S N ((cfg J S N).discover s k x y false)
      (drawLine u (ident x) (ident y) false) := by
  have bank := setup_bank (s := J) (Z := S) cap
  have core := (stay M cap).core s h
  have sp := (stay M cap).space s h
  obtain ⟨v,_,side,ry,rz⟩ := core.virgin inp un
  have pay := grow_pays (source h) v side x k false
  simp only [drawLine,q.book.mate,Bool.false_eq_true,ite_false]
  exact ⟨q.book,clear_grow bank ident_inj q.unseen x y k false,q.used,q.numeric,
    q.line.keep pay rfl,bind_simple (q.named h) (source h) v x k,
    grow_written (source h) sp v ry rz ident_inj q.slots m k false,q.log.same rfl rfl,q.wide.same rfl⟩

theorem Displays.reuse (q : Displays J S N s u) (cap : 2*p ≤ N) (h : workset M N s)
    (scan : (cfg J S N).MergeScan s k x y) (found : s.fork x y = some f)
    (ne : f.left ≠ f.right) :
    Displays J S N ((cfg J S N).reuse s k x y f)
      (drawFork u (ident x) (ident y) (armsOf ident s f)) := by
  have bank := setup_bank (s := J) (Z := S) cap
  have r := (scan.found bank found).1
  have data := history cap h
  have off : (armsOf ident s f).1 ≠ (armsOf ident s f).2.1 := ident_inj.ne ne
  simp only [drawFork,ite_eq_right off]
  exact ⟨q.book,fun i m => (q.unseen i m).trans (keep_reuse r k).symm,q.used,q.numeric,
    q.line.keep (reuse_pays bank scan found) rfl,bind_reuse (q.named h) bank scan found ne,
    reuse_written bank scan found ne (q.named h) (available cap h) data.1 data.2.1 q.slots,q.log.same rfl rfl,q.wide.same rfl⟩

/-! Correctness of each update with an actual pivot. In particular the
second name is the mate at growth and the first low entrance at a merge. -/
theorem Displays.immediate (q : Displays J S N s u) (cap : 2*p ≤ N) (h : workset M N s)
    (slot : (cfg J S N).model.vl s k i = some x)
    (inp : ((cfg J S N).model (F := F)).input j = some y)
    (un : (cfg J S N).model.unseen s y = true) (hit : (cfg J S N).model.edge s x y = true) :
    Displays J S N ((cfg J S N).discover s k x y true)
      (drawLine u (ident x) (ident y) true) := by
  let c := cfg J S N
  let d := c.make s x y (c.pair y)
  have bank := setup_bank (s := J) (Z := S) cap
  have core := (stay M cap).core s h
  have sp := (stay M cap).space s h
  have m : s.Listed x := ⟨k,VL.member slot⟩
  obtain ⟨v,_,side,ry,rz⟩ := core.virgin inp un
  have valid := core.instant_valid sp v slot hit
  have pay := grow_pays (source h) v side x k true
  have eq : c.base y = !d.tipRow := valid.sideG
  rw [eq] at pay
  have bnd := bind_instant (q.named h) (source h) sp v x k
  have tag := tagged_grow (source h) sp ident_inj (q.named h).cap bnd
  have num := q.repaint_ok cap h (core.whole sp (core.pair_whole v)) valid
    (c.grow_two s x y) pay rfl rfl rfl tag
  simp only [drawLine,q.book.mate,ite_true,addBud,q.book.pin_eq (c.pair y) _ q.used]
  exact ⟨q.book,clear_grow bank ident_inj q.unseen x y k true,num.1,num.2.1,num.2.2.1,
    bnd,grow_written (source h) sp v ry rz ident_inj q.slots m k true,num.2.2.2.1,num.2.2.2.2⟩

theorem Displays.inserted (q : Displays J S N s u) (cap : 2*p ≤ N) (h : workset M N s)
    (scan : (cfg J S N).MergeScan s k x y) (found : s.fork x y = some f)
    (m : (cfg J S N).NewArm s f z) :
    Displays J S N ((cfg J S N).insertArm s k x y f ((cfg J S N).step s f z))
      (drawFork u (ident x) (ident y) (armsOf ident s f)) := by
  let c := cfg J S N
  let d := c.step s f z
  have bank := setup_bank (s := J) (Z := S) cap
  have core := (stay M cap).core s h
  have sp := (stay M cap).space s h
  have data := history cap h
  have r := (scan.found bank found).1
  have valid := m.valid core sp
  have pay := arm_pays bank scan found m data.2.1
  have eq : c.base z = !d.tipRow := valid.sideG
  rw [eq] at pay
  have bnd := bind_insert (q.named h) bank scan found m
  have tag := tagged_merge (source h) sp ident_inj z (q.named h).cap bnd
  have num := q.repaint_ok cap h (core.whole sp (fun _ _ e => f.whole s e)) valid
    (scan.two bank found m.same m.first) pay rfl rfl rfl tag
  obtain ⟨v,low,one,two,_⟩ := both_heads bank scan found m
  have id₂ : (Tape.raw ident (entrances s f.low)).2 0 = ident (f.low.head?.getD z) := by
    rw [head_id ident two,low];rfl
  have joint : (armsOf ident s f).1 = (armsOf ident s f).2.1 := congrArg ident m.same
  simp only [drawFork,ite_eq_left joint]
  simp only [addBud,armsOf,head_id ident one,id₂,q.book.pin_eq (f.inside s) _ q.used]
  exact ⟨q.book,fun i hi => (q.unseen i hi).trans (keep_insert bank r sp i hi k z).symm,
    num.1,num.2.1,num.2.2.1,bnd,
    HI.inserted bank scan found m (q.named h) (available cap h) data.1 data.2.1 q.slots, num.2.2.2.1,num.2.2.2.2⟩

end NR53.Ordinary.HI

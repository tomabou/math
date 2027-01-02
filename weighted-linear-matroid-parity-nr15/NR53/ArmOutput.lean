import NR53.ShelfBatch
import NR53.QueueReady
import NR53.ShelfCost
import NR53.StrandCost

/-! The previous parent length suffices for turning either arm,
including after insertion of a fresh bud and tip. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
section
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}
variable {e : V → ℕ} {a : ArmIndex} {j : ℕ} {t : UMP.HI.State V F}

section

abbrev Switch := Strand × Strand × Mem Bool × Mem ℕ × Mem Strand

def elbows (w : Switch) (i : ℕ) : Strand × Strand × Strand :=
  let d := w.2.2.2.2 (Union.read w.2.2.2.1 i)
  if w.2.2.1 i then (w.2.1,w.1,d) else (w.1,w.2.1,d)

def turn (w : Switch) (i : ℕ) :=
  let d := elbows w i
  bend d.1 d.2.1 d.2.2

def switchOn (a : ArmIndex) (u : Shelves) (x y : ℕ) (high : Ids) : Switch :=
  (u.2.2 x,u.2.2 y,Tape.mark id high,a.2.2.1,u.2.2)

omit [Fintype V] [Field F] [DecidableEq F] in
theorem split_turn {d : Strand} {r : ℕ}
    (e : V → ℕ) (c : Config V) (n : q ≠ [])
    (cut : UMP.HI.Config.split c.real p x r) (len : d.2.1 = 2*r) :
    strand e c (Path.upper q p x) = bend (strand e c q) (strand e c p) d := by
  obtain ⟨l,h,rfl,un,eq⟩ := cut
  change (l.filter c.real).length = 2*r at eq
  change strand e c ((q ++ (suffix (l ++ x :: h) x).reverse) ++ [x]) = _
  rw [suffix_split un]
  unfold bend strand
  dsimp only
  rw [Tape.glue_raw,len,← eq,List.filter_append (l₁ := l),List.drop_left]
  rw [List.filter_append,List.filter_append,List.filter_reverse]
  cases q with
  | nil => contradiction
  | cons a b =>
    cases flag : c.real x <;> simp [flag]

omit [Fintype V] [Field F] [DecidableEq F] [DecidableEq V] in
theorem marked_high (inj : Function.Injective e) (l : s.labeled z = false) (f : UMP.HI.Fork V) :
    Tape.mark id (Tape.raw e (entrances s f.high)) (e z) = true ↔ z ∈ f.high := by
  rw [Tape.mark_raw]
  simp [inj.eq_iff,in_entrances,l]

omit [Fintype V] [DecidableEq F] in
theorem lift_live {d : Step2 V} (w : Walks s) (sp : c.Splice s d) (l : s.labeled x = true) :
    (s.pivot d).path x ≠ [] := by
  simp only [UMP.HI.State.pivot,UMP.HI.State.liftPath,ite_eq_right (sp.fresh x l).2]
  split
  · simp [Path.splice]
  · exact nonempty_path w l

end

/-! One split per incoming vertex suffices to reconstruct precisely
the same projected path as in the mathematical merge. -/
section
variable {w : Shelves}

theorem contact_slots (scan : c.MergeScan s k x y) :
    s.Listed x ∧ s.Listed y ∧ c.height s x + c.height s y = 2*k+1 := by
  have ok := scan.step.ready.good
  obtain ⟨h,i,j,_,_,hi,_,_,u,v,_⟩ := scan
  have mx : x ∈ s.vl.bucket h := List.mem_of_getElem? u
  have my : y ∈ s.vl.bucket (2*k+1-h) := List.mem_of_getElem? v
  refine ⟨⟨_,mx⟩,⟨_,my⟩,?_⟩
  rw [(ok.1.1.places.slots _ _ mx).2,(ok.1.1.places.slots _ _ my).2]
  omega

theorem switch_bound (bank : c.Bank) (scan : c.MergeScan s k x y) (a : ArmIndex)
    (old : Housed e c s w) (hi : Ids) :
    let v := switchOn a w (e x) (e y) hi
    v.1.2.1 + v.2.1.2.1 = 4*k+2 := by
  have core := bank.beforeChart.core s scan.step.ready.good
  obtain ⟨lx,ly,_⟩ := scan.contacts bank
  obtain ⟨mx,my,eq⟩ := contact_slots scan
  simp only [switchOn,old.str mx,old.str my,strand_length]
  rw [show Path.mass c.real (s.path x) = 2*c.height s x from core.mass x lx,
    show Path.mass c.real (s.path y) = 2*c.height s y from core.mass y ly]
  omega

theorem turn_exact (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (g : Named e c s a) (act : s.Available)
    (old : Housed e c s w) (now : Housed e c t w) (same : t.vl = s.vl)
    (nx : t.path x ≠ []) (ny : t.path y ≠ []) (m : z ∈ entrances s f.arms)
    (cut : UMP.HI.Config.split c.real (t.path (chosen f x y z)) z (c.height s (s.parent z))) :
    turn (switchOn a w (e x) (e y) (Tape.raw e (entrances s f.high))) (e z) =
      strand e c (t.armsPath f x y z) := by
  have ok := scan.step.ready.good
  have core := bank.beforeChart.core s ok
  obtain ⟨mx,my,_⟩ := contact_slots scan
  have l : t.Listed x := by unfold UMP.HI.State.Listed;rw [same]; exact mx
  have r : t.Listed y := by unfold UMP.HI.State.Listed;rw [same]; exact my
  have un := (in_entrances.mp m).2
  have mp := (old_key g ok act (scan.found bank found).1 m).2
  have mass : (w.2.2 (e (s.parent z))).2.1 = 2*c.height s (s.parent z) := by
    rw [old.str mp,strand_length]
    exact core.mass _ (listed_label ok mp).1
  have par : Union.read a.2.2.1 (e z) = e (s.parent z) :=
    g.pred _ (ok.2.2.1.tracked.names.waiting _ un)
  simp only [turn,elbows,switchOn,par,now.str l,now.str r,marked_high g.inj un,
    UMP.HI.State.armsPath]
  by_cases i : z ∈ f.high
  · simp only [ite_eq_left i,chosen] at cut ⊢
    exact (split_turn e c ny cut mass).symm
  · simp only [ite_eq_right i,chosen] at cut ⊢
    exact (split_turn e c nx cut mass).symm

end

end

/-! The bound on an emitted strand depends only on the two contact
levels. Both accumulated strands are read and the suffix is copied. -/
section
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {X : Type} {T U : I → ℝ}

theorem turn_bound (w : Switch) (i : ℕ) :
    (turn w i).2.1 ≤ w.1.2.1 + w.2.1.2.1 := by
  unfold turn elbows
  split <;> simp only [bend,Tape.glue,Tape.glueSize] <;> omega

theorem fixed_elbows : Fixed F (fun m : Switch × ℕ => elbows m.1 m.2) := by
  have v := Fixed.var (F := F) (X := Switch × ℕ)
  have u := v.fst.snd.snd
  have q := u.snd.snd.get (Union.fixed_read u.snd.fst v.snd)
  have x := v.fst.fst
  have y := v.fst.snd.fst
  exact (u.fst.get v.snd).branch (y.pair (x.pair q)) (x.pair (y.pair q))

theorem paid_turn (w : I → Switch) (j : I → ℕ) (h : Budget T)
    (le : ∀ i, (((w i).1.2.1 + (w i).2.1.2.1 : ℕ) : ℝ) ≤ T i) :
    Paid F (fun i => (w i,j i)) (fun i => turn (w i) (j i)) T := by
  let r := fun i => elbows (w i) (j i)
  exact (fixed_elbows.paid _ h).seq (paid_bend (fun i => (r i).1) (fun i => (r i).2.1)
    (fun i => (r i).2.2) h (fun i => (Nat.cast_le.mpr (turn_bound _ _)).trans (le i)))

def give (w : Switch) (a : Shelves) (l : Ids) (j : ℕ) := saveAll a l j (turn w)

theorem paid_give (w : I → Switch) (a : I → Shelves) (l : I → Ids) (j : I → ℕ)
    (h : Budget T) (u : Budget U) (lim : ∀ i, ((l i).1:ℝ)*U i ≤ T i)
    (le : ∀ i, (((w i).1.2.1 + (w i).2.1.2.1 : ℕ) : ℝ) ≤ U i) :
    Paid F (fun i => (w i,a i,l i,j i)) (fun i => give (w i) (a i) (l i) (j i)) T :=
  paid_saveAll w a l j (fun i => turn (w i)) h u lim
    (paid_turn (fun z => w z.1) (Tape.cell l) (fun z => u z.1) (fun z => le z.1))

end

/-! Forward lists expose the two first entrances and the one batch
to be sorted. Only names from the guarded ascent are used. -/
section
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}
variable {e : V → ℕ} {a : ArmIndex} {j : ℕ} {t : UMP.HI.State V F}
variable {w : Shelves}

abbrev Arms := ℕ × ℕ × Ids × Ids × Ids

def orient (v : Ends) : Arms :=
  let p := Tape.glue (Tape.nil,v.2.2.1,0)
  (v.1,v.2.1,p,Tape.glue (Tape.nil,v.2.2.2,0),Tape.glue (p,v.2.2.2,0))

def armsOf (e : V → ℕ) (s : UMP.HI.State V F) (f : UMP.HI.Fork V) : Arms :=
  (e f.left,e f.right,Tape.raw e (entrances s f.high),
    Tape.raw e (entrances s f.low),Tape.raw e (entrances s f.arms))

def dropTag (q : Arms) := if q.1 = q.2.1 then q.2.2.1.2 0 + 1 else 0

def distribute (a : ArmIndex) (w : Shelves) (x y : ℕ) (q : Arms) :=
  let j := dropTag q
  give (switchOn a w x y q.2.2.1) w (arrange a j q.2.2.2.2) j

omit [Field F] [Fintype V] [DecidableEq F] [DecidableEq V] in
theorem orient_exact (e : V → ℕ) (a : ArmIndex) (s : UMP.HI.State V F) (f : UMP.HI.Fork V) :
    orient (report e a s f).2 = armsOf e s f := by
  have rev (p : List V) : Tape.glue (Tape.nil,Tape.raw e p.reverse,0) = Tape.raw e p := by
    rw [← Tape.raw_nil e,Tape.glue_raw]
    simp
  simp [orient,report,point,rev,Tape.glue_raw,armsOf,arm_names]

omit [Field F] [Fintype V] [DecidableEq F] [DecidableEq V] in
theorem head_id (e : V → ℕ) (h : p.head? = some z) : (Tape.raw e p).2 0 = e z := by
  cases p with
  | nil => contradiction
  | cons i p => cases h; rfl

theorem reuse_written (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (ne : f.left ≠ f.right)
    (g : Named e c s a) (act : s.Available) (ord : SlotOrder s) (quiet : s.Quiet)
    (old : Housed e c s w) :
    Housed e c (c.reuse s k x y f) (distribute a w (e x) (e y) (armsOf e s f)) := by
  have ok := scan.step.ready.good
  have r := (scan.found bank found).1
  have q := reuse_keys bank scan found ne g act ord quiet
  have tag : dropTag (armsOf e s f) = 0 := ite_eq_right (g.inj.ne ne)
  simp only [distribute,tag]
  simp only [give,armsOf,q.sorted (earning bank scan found)]
  change Housed e c (s.install c (s.batch c f) (s.armsPath f x y) none) _
  apply old.install g.inj (fun _ m => (listed_label ok m).1) _ _ q.retiring
  intro z m
  obtain ⟨lx,ly,_⟩ := scan.contacts bank
  exact turn_exact bank scan found g act old old rfl
    (nonempty_path ok.2.2.1.walks lx) (nonempty_path ok.2.2.1.walks ly) m
    (r.before (in_entrances.mp m))

end

end NR53.Ordinary.HI

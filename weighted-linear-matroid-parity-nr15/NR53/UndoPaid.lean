import NR53.UndoValid
import NR53.TripleCost

/-! Scalar Schur updates on the addressed rows and columns. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI.Capture
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Route
variable {r p N j k a : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s : Arena F p r N} {u : HI.Frame F} {z : Ordinary.State F} {d : ℕ}
open UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced UMP.HI.Reverse.Heads
open UMP.Frozen (Cross Pivot)
variable {t : UMP.HI.State (Node p r N) F} {f : File F} {H : Finset (Node p r N)}
  {x y : Node p r N} {q : Node p r N × Node p r N} {ds : List (Step2 (Node p r N))}
  {T : UMP.Stored.Packed F J S} {A : Mat F r p}

section
variable {u₀ : Step2 (Node p r N)} {w : Pin × ℕ}
  {l ys : List (Step2 (Node p r N))}
variable {us vs : List (Pivot (Node p r N))}
variable {G : Grid F}

def back (p : Pin) (G : Grid F) (i j : ℕ) :=
  G i j - G i (newCol p) * (G (newRow p) (newCol p))⁻¹ * G (newRow p) j

def paintBack (f : File F) (w : Pin × ℕ) (G : Grid F) :=
  printAll w.1 w.2 (back w.1 G) G (axes f w.1)

omit [DecidableEq F] in
theorem Identifies.addr (h : Identifies t u₀ w) :
    newRow w.1 = ident u₀.pivot.row ∧ newCol w.1 = ident u₀.pivot.col := by
  cases v : u₀.tipRow <;> simp [newRow,newCol,h.side,h.tip,h.bud,Step2.pivot,v]

omit [DecidableEq F] in
theorem Identifies.back {B : Node p r N → Node p r N → F}
    (h : Identifies t u₀ w) (g : gridOK ident B G) :
    gridOK ident (u₀.pivot.eliminate B) (Capture.back w.1 G) := by
  intro x y
  unfold gridOK at g
  simp only [Capture.back,h.addr.1,h.addr.2,g,Pivot.eliminate]

theorem HitFile.paint (h : HitFile J S t a ds f) (w₀ : Identifies t u₀ w)
    (m : u₀ ∈ ds) (eq : drop J S t a ds = us ++ u₀.pivot :: vs)
    (g : gridOK ident (Pivot.run t.A us) G) :
    gridOK ident (u₀.pivot.eliminate (Pivot.run t.A us)) (paintBack f w G) := by
  let B := Pivot.run t.A us
  intro x y
  rw [← w₀.back g x y]
  apply print_right
  by_cases et : G (ident x) (ident y) = back w.1 G (ident x) (ident y)
  · exact .inl et
  right
  rw [w₀.back g, g x y] at et
  have l : B x u₀.pivot.col ≠ 0 := fun z => et (by simp [Pivot.eliminate,← show B = Pivot.run t.A us from rfl,z])
  have r : B u₀.pivot.row y ≠ 0 := fun z => et (by simp [Pivot.eliminate,← show B = Pivot.run t.A us from rfl,z])
  cases ht : u₀.tipRow
  · have x₁ := h.undo_small w₀ eq x (.inr (by simpa [Step2.pivot,ht] using l))
    have y₁ := h.axis w₀ m eq y (by simpa [Step2.pivot,ht] using r)
    refine ⟨ident y,y₁.imp_left (fun q => by rw [w₀.tip,q]),?_⟩
    simp only [covered,HI.crossAt,w₀.side,ht,w₀.bud,Bool.false_eq_true,ite_false,
      Prod.mk.injEq,and_true]
    exact x₁.imp_left (congrArg ident)
  · have x₁ := h.axis w₀ m eq x (by simpa [Step2.pivot,ht] using l)
    have y₁ := h.undo_small w₀ eq y (.inl (by simpa [Step2.pivot,ht] using r))
    refine ⟨ident x,x₁.imp_left (fun q => by rw [w₀.tip,q]),?_⟩
    simp only [covered,HI.crossAt,w₀.side,ht,w₀.bud,↓reduceIte,
      Prod.mk.injEq,true_and]
    exact y₁.imp_left (congrArg ident)

end

/-! Fixed circuits for decoding each ticket and for every scalar correction. -/
section
variable {X : Type} {I : Type*} {U : I → ℝ}

theorem fixed_last {f : X → File F} (h : Fixed F f) :
    Fixed F (fun z => lastPanel (f z)) := h.snd.fst.fst.snd.snd.snd.snd

theorem fixed_load {f : X → File F} {k : X → ℕ} (h : Fixed F f) (v : Fixed F k) :
    Fixed F (fun z => loadPin (f z) (k z)) := by
  have b := (fixed_last h).fst.fst
  have i := (((Fixed.num 2).times b.fst).inc b.snd.fst).inc ((Fixed.num 2).times v)
  have q := ((fixed_ticket h i).fst.eq (.num 0)).neg
  have d := q.branch i (i.inc (.num 1))
  have z := fixed_ticket h d
  exact (((z.snd.fst.pair z.snd.snd.fst).pair ((d.pair (z.fst.dec (.num 1))).pair q))).pair
    z.snd.snd.snd

theorem fixed_back {p : X → Pin} {G : X → Grid F} {i j : X → ℕ}
    (e : Fixed F p) (h : Fixed F G) (u : Fixed F i) (v : Fixed F j) :
    Fixed F (fun x => back (p x) (G x) (i x) (j x)) := by
  have a := e.snd.snd.branch e.snd.fst.snd e.snd.fst.fst
  have b := e.snd.snd.branch e.snd.fst.fst e.snd.fst.snd
  have r := ((Fixed.lit 1).div ((h.get a).get b)).congr (fun _ => one_div _)
  exact ((h.get u).get v).sub ((((h.get u).get b).mul r).mul ((h.get a).get v))

theorem fixed_imprint {p : X → Pin} {G H : X → Grid F} {i j : X → ℕ}
    (e : Fixed F p) (h : Fixed F G) (g : Fixed F H) (u : Fixed F i) (v : Fixed F j) :
    Fixed F (fun x => imprint (p x) (back (p x) (G x)) (H x) (i x) (j x)) := by
  have t := e.snd.snd.branch (u.pair v) (v.pair u)
  exact (g.pair (t.pair (fixed_back e h t.fst t.snd))).seq fixed_ink

theorem fixed_triple {p : X → Pin} {G H : X → Grid F} {i b : X → ℕ}
    (e : Fixed F p) (h : Fixed F G) (g : Fixed F H) (u : Fixed F i) (v : Fixed F b) :
    Fixed F (fun x => triple (p x) (b x) (back (p x) (G x)) (H x) (i x)) := by
  have a := fixed_imprint e h g u e.snd.fst.fst
  exact fixed_imprint e h (fixed_imprint e h a u e.fst.snd) u v

/-! The branch assembling the short scan list pays for the ancestor table
and for every cell of the concatenation. The long branch tabulates all names. -/
theorem paid_joint (l r : I → Ids) (h : Budget U)
    (b : ∀ i, (((l i).1 + (r i).1:ℕ):ℝ) ≤ U i) :
    Paid F (fun i => (l i,r i)) (fun i => joint (l i) (r i)) U := by
  have a := Fixed.var (F := F) (X := Ids × Ids)
  have s := Fixed.var (F := F) (X := (Ids × Ids) × ℕ)
  have n := a.fst.fst.inc a.snd.fst
  have w := Fixed.by_test (s.snd.lt s.fst.fst.fst) (s.fst.fst.snd.get s.snd)
    (s.fst.snd.snd.get (s.snd.dec s.fst.fst.fst))
  exact (n.paid _ h).pair (n.payTab (.num 0) w _ h b)

theorem paid_axes (f : I → File F) (p : I → Pin) (h : Budget U)
    (e : ∀ i, ((f i).1.1:ℝ) ≤ U i) (b : ∀ i, ((axes (f i) (p i)).1:ℝ) ≤ U i) :
    Paid F (fun i => (f i,p i)) (fun i => axes (f i) (p i)) U := by
  apply Paid.split (p := fun i => (p i).2.2) h Paid.input.snd.snd.snd
  · let L := {i : I // (p i).2.2 = true}
    let x := fun i : L => (f i,p i)
    let l := fun i : L => (chart (lastPanel (f i))).2.2
    let r := fun i : L => tips (f i) (p i).2.1.1
    have w : Budget (fun i : L => U i) := fun i => h i
    have s := Fixed.var (F := F) (X := File F × Pin)
    have v := Fixed.var (F := F) (X := (File F × Pin) × ℕ)
    have g := s.fst.fst.fst.payTab (.num 0)
      (fixed_ancestor v.fst.fst v.fst.snd.snd.fst.fst v.snd) x w (fun i => e i)
    have left := (fixed_last s.fst).snd.snd.fst.snd.snd.paid x w
    have right := (s.fst.fst.fst.paid x w).pair g
    have j := paid_joint (F := F) l r w (fun i => by
      have z := b i
      rw [axes,ite_eq_left i.property] at z
      exact z)
    exact ((left.pair right).seq j).congr (fun i => by rw [axes,ite_eq_left i.property])
  · let L := {i : I // (p i).2.2 ≠ true}
    let x := fun i : L => (f i,p i)
    have w : Budget (fun i : L => U i) := fun i => h i
    have n := (Fixed.var (F := F) (X := File F × Pin)).fst.fst.snd
    have lim : ∀ i : L, ((f i).1.2:ℝ) ≤ U i := fun i => by
      have z := b i
      rw [axes,ite_eq_right i.property] at z
      exact z
    exact ((n.paid x w).pair (n.payTab (.num 0) Fixed.right x w lim)).congr
      (fun i => by rw [axes,ite_eq_right i.property];rfl)

end

/-! Undo the pivots that have no surviving cut. The scan visits them in
reverse allocation order and takes the addresses directly from the file. -/
section
variable {u₀ : Step2 (Node p r N)} {w : Pin × ℕ}
  {l ys : List (Step2 (Node p r N))}
variable {us vs : List (Pivot (Node p r N))}

section
variable {G : Grid F}

def steps (f : File F) := (HI.chart (lastPanel f)).1.1
def atStep (f : File F) (i : ℕ) := loadPin f (steps f - 1 - i)
def undo (f : File F) (i : ℕ) (G : Grid F) :=
  let w := atStep f i
  if splitsPair f w.1.2.1.2 w.1.2.1.1 then G else paintBack f w G

def recover (f : File F) := scan (HI.chart (lastPanel f)).2.1 (undo f)
def numeric (f : File F) := recover f (steps f)

omit [DecidableEq F] in
theorem run_end {V : Type} (B : V → V → F) (l : List (Pivot V)) (u : Pivot V) :
    Pivot.run B (l ++ [u]) = u.eliminate (Pivot.run B l) := by
  induction l generalizing B with
  | nil => rfl
  | cons d l ih => exact ih (d.eliminate B)

namespace HitFile
variable (h : HitFile J S t a ds f)
include h

theorem length : steps f = ds.length := h.chart.view.used.trans h.order.2.1.symm

theorem address (e : ds = l ++ u₀ :: ys) :
    Identifies t u₀ (atStep f l.length) := by
  rw [atStep,h.length,show ds.length - 1 - l.length = ys.length by
    rw [e,List.length_append,List.length_cons];omega]
  exact h.ticket_ok e

theorem one (e : ds = l ++ u₀ :: ys) (g : gridOK ident (Pivot.run t.A (drop J S t a l)) G) :
    gridOK ident (Pivot.run t.A (drop J S t a (l ++ [u₀]))) (undo f l.length G) := by
  have w := h.address e
  have mem : u₀ ∈ ds := by rw [e];simp
  have nm : Model.Frame.Named u₀.pivot = (u₀.tip,u₀.bud) := by
    cases q : u₀.tipRow <;> simp [Model.Frame.Named,Step2.pivot,q]
  have tag := h.chart.keep (h.member mem)
  change splitsPair f (ident u₀.tip) (ident u₀.bud) = true ↔ _ at tag
  have d : (cfg J S N).dropPivot t a u₀.pivot = true ↔ (u₀.tip,u₀.bud) ∉ keptPairs J S t a := by
    rw [dropPivot,nm,decide_eq_true_eq];rfl
  simp only [undo,w.tip,w.bud,tag]
  by_cases m : (u₀.tip,u₀.bud) ∈ keptPairs J S t a
  · have no := mt d.mp (not_not.mpr m)
    rw [ite_eq_left m]
    simpa only [drop,List.map_append,List.filter_append,List.map_singleton,
      List.filter_cons_of_neg no,List.filter_nil,List.append_nil] using g
  rw [ite_eq_right m]
  have yes := d.mpr m
  have eq : drop J S t a ds = drop J S t a l ++ u₀.pivot :: drop J S t a ys := by
    rw [e,drop,List.map_append,List.map_cons,List.filter_append,List.filter_cons_of_pos yes];rfl
  have endEq : drop J S t a (l ++ [u₀]) = drop J S t a l ++ [u₀.pivot] := by
    rw [drop,List.map_append,List.map_singleton,List.filter_append,List.filter_cons_of_pos yes];rfl
  rw [endEq,run_end]
  exact h.paint w mem eq g

theorem partial_run (e : ds = l ++ ys) :
    gridOK ident (Pivot.run t.A (drop J S t a l)) (recover f l.length) := by
  induction l using List.reverseRecOn generalizing ys with
  | nil => exact h.chart.view.numeric
  | append_singleton l d ih =>
    rw [List.append_assoc,List.singleton_append] at e
    rw [List.length_append,List.length_singleton,recover,scan]
    exact h.one e (ih e)

theorem correct : gridOK ident (reduced (cfg J S N) t a (ds.map Step2.pivot)) (numeric f) := by
  rw [numeric,h.length]
  exact h.partial_run (List.append_nil ds).symm

end HitFile

end

/-! Charge the full-width scan only when the bud is basic. The
remaining steps use the short list and one lookup per earlier round. -/
section

def effort (f : File F) (j : ℕ) :=
  f.1.1 + (axes f (atStep f j).1).1 + 1

def short (f : File F) :=
  f.1.1 + (HI.chart (lastPanel f)).2.2.1 + f.1.1 + 1

theorem side_append {V : Type} (l y : List (Pivot V)) (b : Bool) :
    sideCount b (l ++ y) = sideCount b l + sideCount b y := by
  induction l with
  | nil => simp [sideCount]
  | cons v l ih =>
    simp only [List.cons_append,sideCount,ih,Nat.add_assoc]

namespace HitFile
variable (h : HitFile J S t a ds f)
include h

theorem sum (e : ds = l ++ ys) :
    ∑ j ∈ range l.length, effort f j ≤
      l.length * short f + sideCount true (l.map Step2.pivot) * f.1.2 := by
  induction l using List.reverseRecOn generalizing ys with
  | nil => simp [sideCount]
  | append_singleton l v ih =>
    rw [List.append_assoc,List.singleton_append] at e
    have b := ih e
    have u := h.address e
    rw [List.length_append,List.length_singleton,sum_range_succ,List.map_append,
      side_append,List.map_singleton,add_mul,add_mul,one_mul]
    simp only [effort,axes,u.side,sideCount,Step2.pivot,short] at *
    rcases Bool.eq_false_or_eq_true v.tipRow with ht|ht <;>
      simp only [ht,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        ↓reduceIte,joint,tips,allNames,add_zero,one_mul,zero_mul] at b ⊢ <;> omega

theorem wide_count : sideCount true (ds.map Step2.pivot) ≤ r := by
  obtain ⟨A,h₀,T,k,x,y,g,m⟩ := h.trace
  exact (scheduleLog_sides h₀ g h.cap (k := k) (t := t) (ds := ds) (by rw [m];rfl)).1

theorem total (width : (HI.chart (lastPanel f)).2.2.1 ≤ 2*r) (ht : a ≤ r) :
    ∑ j ∈ range (steps f), effort f j ≤ 2*p*(4*r+1)+r*span p r N := by
  rw [h.length]
  have le : short f ≤ 4*r+1 := by unfold short;rw [h.chart.height];omega
  exact (h.sum (List.append_nil ds).symm).trans
    (Nat.add_le_add (Nat.mul_le_mul h.order.1 le)
      (Nat.mul_le_mul h.wide_count h.chart.width.le))

end HitFile

end

end

/-! Implementation of one reverse step. No matrix-valued arithmetic operation
is used. Only the cells accessed in the fold evaluate a correction. -/
section
variable {X : Type} {I : Type*} {U : I → ℝ}

theorem fixed_steps {f : X → File F} (h : Fixed F f) :
    Fixed F (fun i => steps (f i)) :=
  (fixed_last h).snd.snd.fst.fst.fst

theorem fixed_at {f : X → File F} {i : X → ℕ} (h : Fixed F f) (v : Fixed F i) :
    Fixed F (fun j => atStep (f j) (i j)) :=
  fixed_load h (((fixed_steps h).dec (.num 1)).dec v)

theorem paid_paint (f : I → File F) (w : I → Pin × ℕ) (G : I → Grid F)
    (h : Budget U) (e : ∀ i, ((f i).1.1:ℝ) ≤ U i)
    (b : ∀ i, ((axes (f i) (w i).1).1:ℝ)+1 ≤ U i) :
    Paid F (fun i => (f i,w i,G i)) (fun i => paintBack (f i) (w i) (G i)) U := by
  let x := fun i => (f i,w i,G i)
  have s := Paid.input (F := F) (a := x) (T := U)
  have l := (s.fst.pair s.snd.fst.fst).seq (paid_axes f (fun i => (w i).1) h e
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (b i)))
  have v := (l.pair s.snd.fst.fst.snd.fst.snd).thenFixed
    (Tape.fixed_push Fixed.left Fixed.right) h
  apply Tape.paid_fold (f := fun i => triple (w i).1 (w i).2 (back (w i).1 (G i)))
    h (U := fun _ => 1) (fun _ => le_rfl) v s.snd.snd
    (by intro i; simp only [Tape.push,Nat.cast_add,Nat.cast_one,mul_one];exact b i)
  have a := Fixed.var (F := F) (X := (File F × (Pin × ℕ) × Grid F) × Grid F × ℕ)
  exact (fixed_triple a.fst.snd.fst.fst a.fst.snd.snd a.snd.fst a.snd.snd
    a.fst.snd.fst.snd).paid _ (fun _ => le_rfl)

theorem paid_undo (f : I → File F) (i : I → ℕ) (G : I → Grid F) :
    Paid F (fun j => ((f j,i j),G j)) (fun j => undo (f j) (i j) (G j))
      (fun j => (effort (f j) (i j):ℝ)) := by
  let x := fun j => ((f j,i j),G j)
  let w := fun j => atStep (f j) (i j)
  let T := fun j => (effort (f j) (i j):ℝ)
  have h : Budget T := fun j => by unfold T effort;exact_mod_cast Nat.le_add_left 1 _
  have e (j) : ((f j).1.1:ℝ) ≤ T j := by unfold T effort;exact_mod_cast (by omega : (f j).1.1 ≤ _)
  have s := Paid.input (F := F) (a := x) (T := T)
  have p := s.fst.thenFixed (fixed_at Fixed.left Fixed.right) h
  have a := (s.fst.fst.pair (p.fst.snd.fst.snd.pair p.fst.snd.fst.fst)).seq
    (paid_split f (fun j => (w j).1.2.1.2) (fun j => (w j).1.2.1.1) h e)
  refine Paid.choose h a Paid.input.snd ?_
  let L := {j : I // splitsPair (f j) (w j).1.2.1.2 (w j).1.2.1.1 = false}
  have y := Fixed.var (F := F) (X := (File F × ℕ) × Grid F)
  have v := y.fst.fst.pair ((fixed_at y.fst.fst y.fst.snd).pair y.snd)
  apply (v.paid (fun j : L => x j) (T := fun j : L => T j) (fun j => h j)).seq
  exact paid_paint (fun j : L => f j) (fun j => w j) (fun j => G j)
    (fun j => h j) (fun j => e j) (fun j => by
      unfold T effort w
      push_cast
      exact add_le_add_left (le_add_of_nonneg_left (by positivity)) _)

end

/-! The terminal state is taken from the actual logged hit. The same
invariant bounds retired rows even when a round ends in a hit. -/
section
variable {c : Simulation F}
variable {t₀ : Arena F z.1.pairs z.1.rows (reserve z)}
  {x₀ y₀ : Node z.1.pairs z.1.rows (reserve z)}
  {ds₀ : List (Step2 (Node z.1.pairs z.1.rows (reserve z)))}
open Ladder.Wall

theorem status_at (z : Ordinary.State F) (k : ℕ) :
    workset (initial z) (reserve z) (frameAt z k) := by
  have cap : 2*z.1.pairs ≤ reserve z := Nat.le_add_right _ _
  have g := (stay (initial z) cap).paths.updates.law.rounds_spec
    (begins (initial z) (reserve z)) (ready (initial z) cap).fits k
  unfold frameAt full
  change Ensures _ _ (full (initial z) (reserve z) k) at g
  unfold full at g
  cases e : (cfg _ _ _).before (fill (initial z) (reserve z+1)) k <;>
    rw [e] at g <;> exact g.1

theorem logged_eq (e : (logged z d).1 = .hit (t₀,ds₀) (d/2) x₀ y₀) :
    frameAt z (d/2+1) = t₀ := by
  have b := (scheduleLog_hit e).1
  rw [equal_schedule (initial z) (Nat.le_add_right _ _)] at b
  exact congrArg Result.state b

theorem hit_file (c : Simulation F) (h : Tall z d)
    (e : (logged z d).1 = .hit (t₀,ds₀) (d/2) x₀ y₀) :
    HitFile (pairsAt z.1 z.2) (unitsAt z.1 z.2) t₀ (d/2) ds₀ (file c z d) :=
  ⟨(logged_eq e) ▸ mapped c h,(logged_eq e) ▸ divides h,Nat.le_add_right _ _,
    z.1.matrix,completed.mp h.valid,_,_,_,_,
    (UMP.Stored.unpack_pack (initial z)).trans (initial_eq h.valid),e⟩

theorem total_cost (c : Simulation F) (h : Tall z d) :
    ∑ j ∈ range (steps (file c z d)), effort (file c z d) j ≤ 8*prepTime z.1 := by
  obtain ⟨t,ds,x,y,w⟩ := hit h
  have l := hit_file c h w
  have v := l.chart.view
  have b := status_at z (d/2+1)
  rw [logged_eq w] at b
  have u := v.lane_bound l.cap h.valid.2 b
  refine (l.total u (by change d/2 ≤ z.1.rows;have := cutoff h;omega)).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_right
    ((z.1.rows+1)*(spanSize z.1+1)) (show 0 < levels z.1 from logFactor_pos _)))
  unfold span reserve spanSize
  nlinarith

/-! The computation exhibits the cut table, terminal search state and
reduced grid on the original address space within one search bound. -/
section
variable {X : Type} {I : Type*} {U : I → ℝ}

theorem paid_numeric (c : Simulation F) (z : I → Ordinary.State F) (d : I → ℕ)
    (h : ∀ i, Tall (z i) (d i)) :
    Paid F (fun i => file c (z i) (d i)) (fun i => numeric (file c (z i) (d i)))
      (fun i => runTime (z i).1) := by
  let f := fun i => file c (z i) (d i)
  let n := fun i => steps (f i)
  have g := (load_bound z).budget
  have t := Fixed.var (F := F) (X := File F)
  apply Paid.amortized (n := n) (s := fun i => recover (f i))
    (U := fun i j => (effort (f i) j:ℝ)) g
    (fun i j _ => by unfold effort;exact_mod_cast Nat.le_add_left 1 _) 8 _
    ((fixed_steps t).paid f g) ((fixed_last t).snd.snd.fst.snd.fst.paid f g)
  · exact paid_undo (fun j : Tick n => f j.1) (fun j => j.2.val)
      (fun j => recover (f j.1) j.2.val)
  · intro i
    unfold runTime
    exact_mod_cast total_cost c (h i)

def record (c : Simulation F) (z : Ordinary.State F) (d : ℕ) :=
  let f := file c z d
  (f,numeric f)

theorem paid_record (c : Simulation F) (z : I → Ordinary.State F) (d : I → ℕ)
    (h : ∀ i, Tall (z i) (d i)) :
    Paid F (fun i => (Route.entry (z i),d i)) (fun i => record c (z i) (d i))
      (fun i => runTime (z i).1) :=
  let w := paid_file c z d h
  w.pair (w.seq (paid_numeric c z d h))

theorem record_ok (c : Simulation F) (h : Tall z d)
    (e : (logged z d).1 = .hit (t₀,ds₀) (d/2) x₀ y₀) :
    HitFile (pairsAt z.1 z.2) (unitsAt z.1 z.2) t₀ (d/2) ds₀ (record c z d).1 ∧
    gridOK ident (reduced (cfg (pairsAt z.1 z.2) (unitsAt z.1 z.2) (reserve z))
      t₀ (d/2) (ds₀.map Step2.pivot)) (record c z d).2 :=
  ⟨hit_file c h e,(hit_file c h e).correct⟩

end

end

end NR53.Ordinary.HI.Capture

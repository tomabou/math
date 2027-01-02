import NR53.LayerReal
import NR53.LayerPick
import NR53.LayerMeet

/-! Select an actual preceding snapshot whose active group is named
by the bud of the retained pair. The search examines one tag per round. -/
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

def facing (f : File F) (x y k : ℕ) := decide (belongs f k x = y+1)
def pickFrame (f : File F) (x y : ℕ) := largest (facing f x y) (fun _ => 0) f.1.1

omit [DecidableEq F] in
theorem witness_frame (h : Mapped J S t a f) (g : Splits J S t a)
    (m : q ∈ keptPairs J S t a) :
    let k := pickFrame f (ident q.1) (ident q.2)
    k < a ∧ belongs f k (ident q.1) = ident q.2+1 := by
  obtain ⟨v,H,l,u⟩ := retained_iff_positive.mp m
  obtain ⟨w,b,r,p,n,e⟩ := h.birth H l
  obtain rfl := unique (g H l) r v (fun eq => n (eq.mp p)) u
  have p₀ : facing f (ident b.1) (ident b.2) (t.tick H) = true :=
    decide_eq_true ((e _).mp p)
  have w₀ := w.trans_eq h.height.symm
  have j := largest_bound (facing f (ident b.1) (ident b.2)) (fun _ => 0) f.1.1
  have k := (largest_spec _ (fun _ => 0) _ _ w₀ p₀).1
  simp only [pickFrame]
  exact ⟨j.elim (fun l => l.trans_eq h.height) (fun l => l.trans_lt (by omega)),
    of_decide_eq_true k⟩

end

/-! Read both prices of a surviving auxiliary pair. The equality is
independent of the orientation in the reduced matrix. -/
section
variable {q₀ : Node z.1.pairs z.1.rows (reserve z) × Node z.1.pairs z.1.rows (reserve z)}

def adjustPair (f : File F) (bud k j : ℕ) : ℤ × ℤ :=
  let p := viaParent (shelf f.2.1 j) bud
  (p,2*(k:ℤ)+1-p)

def auxLevels (f : File F) (x y : ℕ) :=
  adjustPair f y (meet f x y) (pickFrame f x y)

structure Graded (J : Selection p) (S : Selection r) (t : UMP.HI.State (Node p r N) F)
    (a : ℕ) (ds : List (Step2 (Node p r N))) (f : File F) : Prop extends
    HitFile J S t a ds f, Data J S t a f where
  priced : ∀ q ∈ keptPairs J S t a, auxLevels f (ident q.1) (ident q.2) =
    (label J S t a q.1,label J S t a q.2)

theorem auxiliary (c : Simulation F) (h : Tall z d)
    (m : q₀ ∈ keptPairs (pairsAt z.1 z.2) (unitsAt z.1 z.2)
      (frameAt z (d/2+1)) (d/2)) :
    let r := label (pairsAt z.1 z.2) (unitsAt z.1 z.2) (frameAt z (d/2+1)) (d/2)
    auxLevels (file c z d) (ident q₀.1) (ident q₀.2) = (r q₀.1,r q₀.2) := by
  have w := (retained_iff_positive.mp m).1
  obtain ⟨k,g,b⟩ := (audit h).extra w
  rw [(times c h).stamp g] at b
  obtain ⟨u,v⟩ := witness_frame (mapped c h) (divides h) m
  have p := pick_ok c h u w v
  dsimp only [auxLevels,adjustPair]
  rw [← p]
  exact Prod.ext rfl (by dsimp only;omega)
variable {c : Simulation F}
variable {t₀ : Arena F z.1.pairs z.1.rows (reserve z)}
  {x₀ y₀ : Node z.1.pairs z.1.rows (reserve z)}
  {ds₀ : List (Step2 (Node z.1.pairs z.1.rows (reserve z)))}
open Ladder.Wall

theorem graded (c : Simulation F) (h : Tall z d)
    (e : (logged z d).1 = .hit (t₀,ds₀) (d/2) x₀ y₀) :
    Graded (pairsAt z.1 z.2) (unitsAt z.1 z.2) t₀ (d/2) ds₀ (file c z d) := by
  refine ⟨hit_file c h e,?_,?_⟩
  · rw [← logged_eq e]
    exact data c h
  · rw [← logged_eq e]
    exact fun _ m => auxiliary c h m

end

/-! Convert the two numeric addresses of an allocated pair back to its
allocation index. No pivot-list traversal is used by the program. -/
section
variable {u₀ : Step2 (Node p r N)} {w : Pin × ℕ}
  {l ys : List (Step2 (Node p r N))}
variable {us vs : List (Pivot (Node p r N))}

def startAux (f : File F) := firstId f 0
def number (f : File F) (x : ℕ) := (x - startAux f) / 2

omit [DecidableEq F] in
theorem start_eq (m : Mapped J S t a f) : startAux f = 2*p+r := by
  simp [startAux,firstId,plain,heightOf,m.view.book.dims]

theorem HitFile.number_eq (h : HitFile J S t a ds f)
    (z : ds = l ++ u₀ :: ys) :
    let x := ident u₀.tip
    let y := ident u₀.bud
    startAux f ≤ x ∧ number f x = ys.length ∧ startAux f ≤ y ∧ number f y = ys.length := by
  obtain ⟨g,_,_,b⟩ := h.order
  rw [z] at g b
  obtain ⟨ub,ut,_,_⟩ := alloc_suffix b
  have cap := h.cap
  have w : ys.length < N+1 := by rw [List.length_append,List.length_cons] at g;omega
  have atId (v : Bool) :
      ident ((cfg J S N).reserve ys.length v) = 2*p+r+2*ys.length+leg v := by
    simp [ident,cfg,UMP.HI.Reverse.setup,Fin.ofNat,Nat.mod_eq_of_lt w]
  have a := (congrArg ident ub).trans (atId _)
  have b := (congrArg ident ut).trans (atId _)
  simp only [number,start_eq h.chart,a,b]
  rcases Bool.eq_false_or_eq_true u₀.tipRow with ht|ht <;> simp [ht,leg] <;> omega

theorem HitFile.which (h : HitFile J S t a ds f) (w : q ∈ t.dummy) :
    let x := ident q.1
    let y := ident q.2
    ∃ j, startAux f ≤ x ∧ number f x = j ∧ startAux f ≤ y ∧ number f y = j ∧
      (loadPin f j).1.2.1.1 = y ∧ (loadPin f j).1.2.1.2 = x ∧ x ≠ y := by
  rw [← h.order.2.2.1,Recorder.names,List.mem_toFinset] at w
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp w
  obtain ⟨l,r,e⟩ := List.append_of_mem m
  obtain ⟨x,y,a,b⟩ := h.number_eq e
  have v := h.ticket_ok e
  refine ⟨_,x,y,a,b,v.bud,v.tip,ident_inj.ne ?_⟩
  have p := h.order.2.2.2
  rw [e] at p
  obtain ⟨p,q,_,_⟩ := alloc_suffix p
  rw [q,p]
  change Sum.inr (Sum.inr (_,u.tipRow)) ≠ Sum.inr (Sum.inr (_,!u.tipRow))
  simp

end

/-! One address space for the original pairs, the basis unit positions,
and both orientations of the retained dummy pairs. -/
section

def realEnd (f : File F) := 2*plain (lastPanel f).1
def axisPin (f : File F) (i : ℕ) := (loadPin f (number f i)).1.2.1

def chooseLevel (f : File F) (i : ℕ) (s t : ℤ × ℤ) : ℤ :=
  if i < realEnd f then (if i%2 = 0 then s.1 else s.2)
  else if i < startAux f then 0 else if i = (axisPin f i).2 then t.1 else t.2

def atAxis (f : File F) (i : ℕ) :=
  chooseLevel f i (lineLevels f (i/2)) (auxLevels f (axisPin f i).2 (axisPin f i).1)

def prices (f : File F) := tab 0 f.1.2 (atAxis f)

inductive Port (J : Selection p) (S : Selection r) (t : UMP.HI.State (Node p r N) F)
    (a : ℕ) : Node p r N → Prop
  | real (i : Fin p) (b : Bool) : Port J S t a (.inl (i,b))
  | unit (i : Fin r) (m : i ∈ S) : Port J S t a (.inr (.inl i))
  | tip (q : Node p r N × Node p r N) (m : q ∈ keptPairs J S t a) : Port J S t a q.1
  | bud (q : Node p r N × Node p r N) (m : q ∈ keptPairs J S t a) : Port J S t a q.2

namespace Graded
variable (h : Graded J S t a ds f)
include h

theorem real_end : realEnd f = 2*p := by simp [realEnd,plain,h.chart.view.book.dims]

theorem input (i : Fin p) (b : Bool) :
    atAxis f (ident (.inl (i,b) : Node p r N)) = label J S t a (.inl (i,b)) := by
  have u : 2*i.val+leg b < 2*p := by simp [leg]; split <;> omega
  have v : (2*i.val+leg b)/2 = i.val := by simp [leg]; split <;> omega
  simp only [atAxis,chooseLevel,ident,h.real_end,ite_eq_left u,v,h.line i]
  cases b <;> simp [column,leg,Nat.add_mod]

theorem root (i : Fin r) (m : i ∈ S) :
    atAxis f (ident (.inr (.inl i) : Node p r N)) = label J S t a (.inr (.inl i)) := by
  let x : Node p r N := .inr (.inl i)
  have g : x ∈ (cfg J S N).roots.toFinset := by simp [x,cfg,Reverse.setup,m]
  have u := h.audit.marked.roots _ g
  simp only [atAxis,ident,chooseLevel,h.real_end,start_eq h.chart,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
    ite_eq_left (Nat.add_lt_add_left i.isLt (2*p))]
  rw [label_old _ _ _ (show t.labeled x = true from u.1),
    show (cfg J S N).height t x = 0 from u.2]
  rfl

theorem reserve_eq (m : q ∈ keptPairs J S t a) :
    atAxis f (ident q.1) = label J S t a q.1 ∧ atAxis f (ident q.2) = label J S t a q.2 := by
  obtain ⟨j,l,u,r,v,w,z,ne⟩ := h.which (retained_iff_positive.mp m).1
  have k : realEnd f ≤ startAux f := by rw [h.real_end,start_eq h.chart];omega
  simp only [atAxis,chooseLevel,axisPin,ite_eq_right (not_lt.mpr (k.trans l)),
    ite_eq_right (not_lt.mpr (k.trans r)),ite_eq_right (not_lt.mpr l),
    ite_eq_right (not_lt.mpr r),u,v,w,z,h.priced q m,ite_eq_right ne.symm,
    ↓reduceIte,and_self]

theorem price (m : Port J S t a x) : prices f (ident x) = label J S t a x := by
  have b : ident x < f.1.2 := by rw [h.chart.width];exact size_id x
  rw [prices,tab_in _ _ b]
  cases m with
  | real i g => exact h.input i g
  | unit i u => exact h.root i u
  | tip e u => exact (h.reserve_eq u).1
  | bud e u => exact (h.reserve_eq u).2

end Graded

end

/-! Bucket, predecessor, and common-round operations in the scalar language. -/
section
variable {X : Type} {I : Type*} {U : I → ℝ}

theorem fixed_listed {u : X → HI.Frame F} {i : X → ℕ} (v : Fixed F u) (j : Fixed F i) :
    Fixed F (fun b => listed (u b) (i b)) := by
  have a := v.snd.snd.snd.snd
  have z := a.snd.fst.get j
  have l := a.fst.get z.fst
  exact (z.snd.lt l.fst).both ((l.snd.get z.snd).eq j)

theorem fixed_height {u : X → HI.Frame F} {i : X → ℕ} (v : Fixed F u) (j : Fixed F i) :
    Fixed F (fun b => heightAt (u b) (i b)) :=
  (v.snd.snd.snd.snd.snd.fst.get j).fst

theorem fixed_parent {u : X → HI.Frame F} {i : X → ℕ} (v : Fixed F u) (j : Fixed F i) :
    Fixed F (fun b => viaParent (u b) (i b)) :=
  fixed_height v (Union.fixed_read (fixed_index v).snd.snd.fst j)

theorem fixed_realPair {f : X → File F} {i j k : X → ℕ}
    (h : Fixed F f) (l : Fixed F i) (r : Fixed F j) (v : Fixed F k) :
    Fixed F (fun z => realPair (f z) (i z) (j z) (k z)) := by
  have w := fixed_last h
  have m := ((Fixed.num 2).scale v.asInt).plus (.int 2)
  have b := h.fst.fst.asInt.plus (.int 1)
  have x := (fixed_height w l).asInt
  have y := (fixed_height w r).asInt
  exact (fixed_listed w l).branch (x.pair (m.minus x))
    ((fixed_listed w r).branch ((m.minus y).pair y) (b.pair b))

theorem paid_meet (f : I → File F) (x y : I → ℕ) (h : Budget U)
    (l : ∀ i, ((f i).1.1:ℝ) ≤ U i) :
    Paid F (fun i => (f i,x i,y i)) (fun i => meet (f i) (x i) (y i)) U := by
  have a := Fixed.var (F := F) (X := (File F × ℕ × ℕ) × ℕ)
  have b := fixed_belongs a.fst.fst a.snd a.fst.snd.fst
  have c := fixed_belongs a.fst.fst a.snd a.fst.snd.snd
  have z := ((b.eq (.num 0)).neg.both (b.eq c)).branch a.snd a.fst.fst.fst.fst
  exact Fixed.left.fst.fst.minimum Fixed.left.fst.fst z _ h l

theorem paid_pickFrame (f : I → File F) (x y : I → ℕ) (h : Budget U)
    (l : ∀ i, ((f i).1.1:ℝ) ≤ U i) :
    Paid F (fun i => (f i,x i,y i)) (fun i => pickFrame (f i) (x i) (y i)) U := by
  have a := Fixed.var (F := F) (X := (File F × ℕ × ℕ) × ℕ)
  have b := fixed_belongs a.fst.fst a.snd a.fst.snd.fst
  exact Fixed.left.fst.fst.argmax (b.eq (a.fst.snd.snd.inc (.num 1))) (.int 0) _ h l

/-! Costed reconstruction of a line or a surviving auxiliary pair. -/
theorem paid_lineLevels (f : I → File F) (i : I → ℕ) (h : Budget U)
    (l : ∀ j, ((f j).1.1:ℝ) ≤ U j) :
    Paid F (fun j => (f j,i j)) (fun j => lineLevels (f j) (i j)) U := by
  have v := Fixed.var (F := F) (X := File F × ℕ)
  have a := (Fixed.num 2).times v.snd
  have x := (v.fst.pair (a.pair (a.inc (.num 1)))).paid (fun j => (f j,i j)) h
  have e := x.seq (paid_meet f (fun j => 2*i j) (fun j => 2*i j+1) h l)
  have w := Fixed.var (F := F) (X := (File F × ℕ × ℕ) × ℕ)
  exact (x.pair e).thenFixed (fixed_realPair w.fst.fst w.fst.snd.fst w.fst.snd.snd w.snd) h

theorem fixed_adjust {f : X → File F} {x k j : X → ℕ}
    (p : Fixed F f) (a : Fixed F x) (q : Fixed F k) (v : Fixed F j) :
    Fixed F (fun i => adjustPair (f i) (x i) (k i) (j i)) := by
  have y := (p.snd.fst.snd.get v).snd.snd.snd.snd
  have u := (fixed_parent y a).asInt
  exact u.pair ((((Fixed.num 2).scale q.asInt).plus (.int 1)).minus u)

theorem paid_auxLevels (f : I → File F) (x y : I → ℕ) (h : Budget U)
    (l : ∀ i, ((f i).1.1:ℝ) ≤ U i) :
    Paid F (fun i => (f i,x i,y i)) (fun i => auxLevels (f i) (x i) (y i)) U := by
  have w := Fixed.var (F := F) (X := (File F × ℕ × ℕ) × ℕ × ℕ)
  exact (Paid.input.pair ((paid_meet f x y h l).pair (paid_pickFrame f x y h l))).thenFixed
    (fixed_adjust w.fst.fst w.fst.snd.snd w.snd.fst w.snd.snd) h

/-! A paid traversal of the entire allocated address space. The bounds
also pay for the unused entries of each partial table. -/
theorem fixed_start {f : X → File F} (h : Fixed F f) :
    Fixed F (fun i => startAux (f i)) := by
  have b := (fixed_last h).fst.fst
  exact (((Fixed.num 2).times b.fst).inc b.snd.fst).inc ((Fixed.num 2).times (.num 0))

theorem fixed_axisPin {f : X → File F} {i : X → ℕ} (h : Fixed F f) (a : Fixed F i) :
    Fixed F (fun j => axisPin (f j) (i j)) :=
  (fixed_load h ((a.dec (fixed_start h)).quot (.num 2))).fst.snd.fst

theorem fixed_select {f : X → File F} {i : X → ℕ} {s t : X → ℤ × ℤ}
    (v : Fixed F f) (a : Fixed F i) (u : Fixed F s) (w : Fixed F t) :
    Fixed F (fun j => chooseLevel (f j) (i j) (s j) (t j)) :=
  Fixed.by_test (a.lt ((Fixed.num 2).times (fixed_last v).fst.fst.fst))
    (Fixed.by_test ((a.rem (.num 2)).eq (.num 0)) u.fst u.snd)
    (Fixed.by_test (a.lt (fixed_start v)) (.int 0)
      (Fixed.by_test (a.eq (fixed_axisPin v a).snd) w.fst w.snd))

theorem paid_atAxis (f : I → File F) (i : I → ℕ) (h : Budget U)
    (l : ∀ j, ((f j).1.1:ℝ) ≤ U j) :
    Paid F (fun j => (f j,i j)) (fun j => atAxis (f j) (i j)) U := by
  let x := fun j => (f j,i j)
  have v := Fixed.var (F := F) (X := File F × ℕ)
  have q := (v.fst.pair (v.snd.quot (.num 2))).paid x h
  have m := fixed_axisPin v.fst v.snd
  have b := (v.fst.pair (m.snd.pair m.fst)).paid x h
  have s := q.seq (paid_lineLevels f (fun j => i j/2) h l)
  have t := b.seq (paid_auxLevels f (fun j => (axisPin (f j) (i j)).2)
    (fun j => (axisPin (f j) (i j)).1) h l)
  have z := Fixed.var (F := F) (X := (File F × ℕ) × (ℤ × ℤ) × ℤ × ℤ)
  exact (Paid.input.pair (s.pair t)).thenFixed
    (fixed_select z.fst.fst z.fst.snd z.snd.fst z.snd.snd) h

theorem paid_prices (f : I → File F) (h : Budget U)
    (q : ∀ j, ((f j).1.2:ℝ)*(((f j).1.1:ℝ)+1) ≤ U j) :
    Paid F f (fun j => prices (f j)) U := by
  let T := fun j => ((f j).1.1:ℝ)+1
  have p : Budget T := fun j => by simp [T]
  let n := fun i => (f i).1.2
  apply Paid.tabulate (n := n) (base := fun _ => (0:ℤ)) (f := fun j => atAxis (f j))
    h p 1 (by intro j;simpa [T,n] using q j) Paid.input.fst.snd ((Fixed.int 0).paid f h)
  exact paid_atAxis (fun j : Tick n => f j.1) (fun j => j.2.val)
    (fun j => p j.1) (fun _ => le_add_of_nonneg_right zero_le_one)

/-! The hit atlas stores scalar prices and a reduced grid. Two snapshot
lookups and one exact equality determine tightness, including zero slack. -/
section

abbrev Atlas (F : Type) := File F × Grid F × Mem ℤ
def atlas (c : Simulation F) (z : Ordinary.State F) (d : ℕ) : Atlas F :=
  let f := file c z d
  (f,numeric f,prices f)

def tight (u : Atlas F) (i j : ℕ) :=
  if equalPrice u.1 i j (u.2.2 i + u.2.2 j) then u.2.1 i j else 0

theorem Graded.deadline (w : Graded J S t a ds f) (x y : Node p r N) :
    ((cfg J S N).frozen t a).positivePart.deadline x y =
      2*(meet f (ident x) (ident y):ℤ)+1 := by
  have e := w.audit.timed.clock ((cfg J S N).status t)
  obtain ⟨k,b⟩ := e.stamp x y
  rw [frozen,UMP.Frozen.Chart.positivePart_deadline e.nonnegative,(b.time_eq e)]
  exact w.times.stamp b

structure Ready (J : Selection p) (S : Selection r) (t : UMP.HI.State (Node p r N) F)
    (a : ℕ) (ds : List (Step2 (Node p r N))) (u : Atlas F) : Prop where
  grading : Graded J S t a ds u.1
  table : gridOK ident (reduced (cfg J S N) t a (ds.map Step2.pivot)) u.2.1
  value : ∀ x, Port J S t a x → u.2.2 (ident x) = label J S t a x

theorem Ready.read {u : Atlas F} (h : Ready J S t a ds u)
    (l : Port J S t a x) (r' : Port J S t a y) :
    tight u (ident x) (ident y) = tightTable J S t a (ds.map Step2.pivot) x y := by
  simp only [tight,h.value x l,h.value y r',h.table x y,h.grading.times.eq_price]
  simp only [tightTable,UMP.Frozen.Chart.keepTight,UMP.Frozen.Chart.slack,cfg,
    h.grading.deadline,sub_eq_zero,label]
  rfl

theorem fixed_tight {u : X → Atlas F} {i j : X → ℕ}
    (h : Fixed F u) (l : Fixed F i) (r : Fixed F j) :
    Fixed F (fun x => tight (u x) (i x) (j x)) :=
  (fixed_equal h.fst l r ((h.snd.snd.get l).plus (h.snd.snd.get r))).branch
    ((h.snd.fst.get l).get r) (.lit 0)

theorem paid_atlas (c : Simulation F) (z : I → Ordinary.State F) (d : I → ℕ)
    (h : ∀ i, Tall (z i) (d i)) :
    Paid F (fun i => (Route.entry (z i),d i)) (fun i => atlas c (z i) (d i))
      (fun i => runTime (z i).1) := by
  have u := paid_record c z d h
  have v := paid_prices (fun i => file c (z i) (d i))
    (show Budget (fun i => rowsTime (z i) (d i)) from fun _ => (time_ge _ _).2)
    (fun i => by
      change (extent (z i):ℝ)*(((d i/2:ℕ):ℝ)+1) ≤ _
      rw [mul_comm,rowsTime]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast logFactor_pos _))
  exact u.fst.pair (u.snd.pair (u.fst.seq (v.grow 3 (fun i => time_le (h i)))))
variable {c : Simulation F}
variable {t₀ : Arena F z.1.pairs z.1.rows (reserve z)}
  {x₀ y₀ : Node z.1.pairs z.1.rows (reserve z)}
  {ds₀ : List (Step2 (Node z.1.pairs z.1.rows (reserve z)))}
open Ladder.Wall

theorem atlas_ok (c : Simulation F) (h : Tall z d)
    (e : (logged z d).1 = .hit (t₀,ds₀) (d/2) x₀ y₀) :
    Ready (pairsAt z.1 z.2) (unitsAt z.1 z.2) t₀ (d/2) ds₀ (atlas c z d) :=
  ⟨graded c h e,(record_ok c h e).2,fun _ m => (graded c h e).price m⟩

end

/-! Both orientations of the alternating form use one lookup in the reduced
grid. The common-round test and the complementary-level test are separate. -/
section

abbrev Address := Bool × ℕ
def coord {V : Type} (e : V → ℕ) : V ⊕ V → Address
  | .inl x => (true,e x)
  | .inr y => (false,e y)

def skew (u : Atlas F) (x y : Address) :=
  if x.1 then (if y.1 then 0 else tight u x.2 y.2)
  else (if y.1 then -tight u y.2 x.2 else 0)

def color (u : Atlas F) (x : Address) := (u.2.2 x.2).toNat
def rootForm (u : Atlas F) (x y : Address) :=
  if color u x + color u y = 2*u.1.1.1+1 then skew u x y else 0

def tagAt (u : Atlas F) (x : ℕ) : Address := (baseAt (lastPanel u.1).1 x,x)

def Both (J : Selection p) (S : Selection r) (t : UMP.HI.State (Node p r N) F) (a : ℕ)
    (z : Node p r N ⊕ Node p r N) := Port J S t a (Sum.elim id id z)

namespace Ready
variable {u : Atlas F} (w : Ready J S t a ds u)
  {i j : Node p r N ⊕ Node p r N}
include w

theorem address (x : Node p r N) :
    coord ident (UMP.HI.PhaseLink.Reduced.tagged J S x) = tagAt u (ident x) := by
  rw [tagAt,w.grading.view.book.side]
  simp only [UMP.HI.PhaseLink.Reduced.tagged,UMP.HI.PhaseLink.Reduced.Named.tag,cfg]
  cases (Reverse.setup J S N).base x <;> rfl

theorem form (l : Both J S t a i) (r : Both J S t a j) :
    skew u (coord ident i) (coord ident j) =
      fixedForm J S t a (ds.map Step2.pivot) i j := by
  cases i <;> cases j <;>
    simp [skew,coord,fixedForm,Face.Stair.Direct.skew]
  · exact w.read l r
  · exact w.read r l

theorem shade (l : Both J S t a i) :
    color u (coord ident i) = slotLevel J S t a i := by
  cases i <;> exact congrArg Int.toNat (w.value _ l)

theorem graded_entry (l : Both J S t a i) (r : Both J S t a j) :
    rootForm u (coord ident i) (coord ident j) =
      gradedForm J S t a (ds.map Step2.pivot) i j := by
  rw [rootForm,w.shade l,w.shade r,w.form l r,w.grading.chart.height];rfl
end Ready

theorem fixed_skew {u : X → Atlas F} {x y : X → Address}
    (h : Fixed F u) (l : Fixed F x) (r : Fixed F y) :
    Fixed F (fun i => skew (u i) (x i) (y i)) := by
  have v := ((Fixed.lit 0).sub (fixed_tight h r.snd l.snd)).congr (fun _ => zero_sub _)
  exact l.fst.branch (r.fst.branch (.lit 0) (fixed_tight h l.snd r.snd))
    (r.fst.branch v (.lit 0))

theorem fixed_rootForm {u : X → Atlas F} {x y : X → Address}
    (h : Fixed F u) (l : Fixed F x) (r : Fixed F y) :
    Fixed F (fun i => rootForm (u i) (x i) (y i)) := by
  have v := (h.snd.snd.get l.snd).clip.inc (h.snd.snd.get r.snd).clip
  have d := ((Fixed.num 2).times h.fst.fst.fst).inc (.num 1)
  exact Fixed.by_test (v.eq d) (fixed_skew h l r) (.lit 0)

theorem fixed_tagAt {u : X → Atlas F} {x : X → ℕ} (h : Fixed F u) (l : Fixed F x) :
    Fixed F (fun i => tagAt (u i) (x i)) :=
  (fixed_baseAt (fixed_last h.fst).fst l).pair l

end

end

end NR53.Ordinary.HI.Capture

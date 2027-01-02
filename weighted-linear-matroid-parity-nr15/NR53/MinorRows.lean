import NR53.MinorInspect
import NR53.MinorCost
import NR53.MinorPrepare

/-! One incidence list is consumed only as far as the first successful pivot. The exact number visited agrees with the mathematical scan. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

section

omit [DecidableEq F] in
theorem Sheet.absent (s : Sheet F) (a : Option (TreeTransfer.Answer s.C s.R)) :
    (s.castAnswer a).1 = false → s.castAnswer a = (false,zeroRelay) := by
  cases a <;> simp [castAnswer,option]

namespace Row
variable (r : Row F)

def scan (l : List (Ticket r.s.C r.s.R)) := TreeTransfer.scan r.s.M r.u l

theorem scan_eq (l : List (Ticket r.s.C r.s.R)) :
    Seek.charge (fun _ => 0) r.check l = (r.scan l).1 ∧
    Seek.result zeroRelay r.check l = r.s.castAnswer (r.scan l).2 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons t l ih =>
    rw [Seek.charge,Seek.result,ih.1,ih.2,Row.check]
    simp only [scan,TreeTransfer.scan]
    cases inspect r.s.M r.u t <;> simp [Sheet.castAnswer,option,add_comm]

end Row

structure Lane (F : Type) [Field F] extends Row F where
  list : List (Ticket s.C s.R)
  two : ∀ t ∈ list, t.rows.length ≤ 2

namespace Lane

def raw (x : Lane F) := (x.toRow.raw,x.s.stack x.list)
def cost (x : Lane F) : ℝ := ((x.scan x.list).1:ℝ) + 1
def result (x : Lane F) := x.s.castAnswer (x.scan x.list).2
def item (i : Seek.Item (list (F := F))) : Visit F :=
  ⟨i.1.toRow,i.2.val,i.1.two _ i.2.property⟩

theorem paid : Paid F raw result (cost (F := F)) := by
  have e := Seek.paid (l := list (F := F)) (a := fun i => i.toRow.raw)
    (f := fun i => i.s.slip) (q := fun i => i.check) (c := fun _ _ => 0)
    fixed_blank fixed_zeroRelay (fun i t => i.s.absent _)
    ((Visit.paid.pull item).mono (fun _ => by simp))
  apply (e.mono (U := cost) (fun i => by rw [(i.scan_eq _).1];exact le_rfl)).congr
  exact fun i => (i.scan_eq _).2

end Lane

end

/-! The outer support scan stops on the same hit as the inner incidence scan. Its guard costs are bounded by the number of support entries. -/
section

structure Ask (F : Type) [Field F] where
  g : Forest F
  u : g.s.C → F
  vec : Mem F
  coeff : ∀ i, vec (g.s.cc i) = u i
  cols : List g.s.C
  nodup : cols.Nodup
  support : ∀ i, i ∈ cols ↔ u i ≠ 0
  cover : ∃ e, TreeTransfer.Covers e g.s.M g.es

namespace Ask
variable (a : Ask F)
def r : Row F := ⟨a.g.s,a.u,a.vec,a.coeff⟩
def list (x : a.g.s.C) := prepare a.g.s.M a.g.s.D a.g.es x
def line (x : a.g.s.C) : Lane F :=
  ⟨a.r,a.list x,by
    intro t ht
    obtain ⟨b,c,_,e,_⟩ := (prepare_mem a.g.s.support t x).mp ht
    rw [e]
    exact pivots_length _ _ _ _⟩
def cost (x : a.g.s.C) := (a.r.scan (a.list x)).1
def reply (x : a.g.s.C) := (a.line x).result
def lookup (l : List a.g.s.C) := query a.g.s.M a.list a.u l

theorem inner (l : List a.g.s.C) :
    Seek.charge a.cost a.reply l ≤ (a.lookup l).1 + l.length ∧
    Seek.result zeroRelay a.reply l = a.g.s.castAnswer (a.lookup l).2 := by
  induction l with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons v l ih =>
    rw [Seek.charge,Seek.result,ih.2]
    simp only [lookup,query,cost,reply,line,Lane.result,r,Row.scan]
    simp only [lookup] at ih
    by_cases h : (TreeTransfer.scan a.g.s.M a.u (a.list v)).2 = none
    · simp only [h,Sheet.castAnswer,option,List.length_cons,Option.isSome_none,
        Bool.false_eq_true,ite_false]
      exact ⟨by omega,trivial⟩
    · obtain ⟨z,e⟩ := Option.ne_none_iff_exists'.mp h
      simp only [e,Sheet.castAnswer,option,List.length_cons,Option.isSome_some,ite_true]
      exact ⟨by omega,trivial⟩

def amount : ℝ := (a.cols.length:ℝ)+1
theorem bound :
    (Seek.charge a.cost a.reply a.cols : ℝ) + 1 ≤ (3:ℕ)*a.amount := by
  obtain ⟨_,h⟩ := a.cover
  have b : (a.lookup a.cols).1 ≤ 2*a.cols.length+1 :=
    (query_forest a.g.s.support h a.g.child a.nodup a.support).1
  have e := (a.inner a.cols).1
  unfold amount
  exact_mod_cast (by omega : Seek.charge a.cost a.reply a.cols + 1 ≤ 3*(a.cols.length+1))

end Ask

end

/-! A complete inactive-row query. Each row is charged in proportion to its own nonzero support, including all guards and the cost of unsuccessful incidences. -/
section

abbrev Channel (F : Type) := Values F × Index

namespace Ask
variable (a : Ask F)
def source : Channel F := (a.r.raw,a.g.assembled)
def raw := (a.source,Reel.image 0 a.g.s.cc a.cols)
def answer : Opt Relay := a.g.s.castAnswer (a.lookup a.cols).2

theorem input (v : a.g.s.C) :
    (a.source.1,a.source.2 (a.g.s.cc v)) = (a.line v).raw := by
  simp only [source,Forest.assembled,Forest.notes,Sheet.bundle,Reel.lookup a.g.s.cinj]
  rfl

theorem paid_query : Paid F raw answer (amount (F := F)) := by
  let L := fun j : Seek.Item (cols (F := F)) => j.1.line j.2.val
  let z := Fixed.var (F := F) (X := Channel F × ℕ)
  have v : Paid F (fun j : Seek.Item (cols (F := F)) => (j.1.source,j.1.g.s.cc j.2.val))
      (fun j => (L j).raw) (fun j => (j.1.cost j.2.val:ℝ)+1) :=
    ((z.fst.fst.pair (z.fst.snd.get z.snd)).paid _ (fun _ => by simp)).congr
      (fun j => j.1.input j.2.val)
  have e := Seek.paid (l := cols (F := F)) (a := source) (f := fun i => i.g.s.cc)
    (q := reply) (c := cost) (Fixed.num 0) fixed_zeroRelay
    (fun i x => i.g.s.absent (i.r.scan (i.list x)).2) (v.seq (Lane.paid.pull L))
  exact (e.grow 3 bound).congr (fun i => (i.inner _).2)

end Ask

end

/-! One new spoke is generated at each nonzero row in a freshly expanded support. The spokes can be prepended to an existing output list. -/
section

abbrev Quad := Arc × Arc
abbrev Stream := Data Quad
def emptyQuad : Quad := ((0,0),(0,0))
def Sheet.code (s : Sheet F) (e : Edge s.C s.R) : Quad :=
  ((s.cc e.x,s.cc e.y),s.rc e.i,s.rc e.j)
def Sheet.items (s : Sheet F) (l : List (Edge s.C s.R)) :=
  Reel.image emptyQuad s.code l

def emit (u : Grid F × Quad × ℕ) : Quad :=
  (u.2.1.1,u.2.2,
    if good (u.1 u.2.2) (u.1 u.2.1.2.1) u.2.1.1 then u.2.1.2.1 else u.2.1.2.2)

theorem fixed_emit : Fixed F (emit (F := F)) := by
  let z := Fixed.var (F := F) (X := Grid F × Quad × ℕ)
  let q := z.snd.fst
  exact q.fst.pair (z.snd.snd.pair
    ((fixed_good (z.fst.get z.snd.snd) (z.fst.get q.snd.fst) q.fst).branch q.snd.fst q.snd.snd))

theorem Sheet.spoke (s : Sheet F) (x y : s.C) (i j k : s.R) :
    emit (s.grid,((s.cc x,s.cc y),s.rc i,s.rc j),s.rc k) =
    s.code (TreeTransfer.spoke s.M x y i j k) := by
  unfold emit good code TreeTransfer.spoke
  simp only [minor,s.entry,decide_eq_true_eq]
  have eq (P : Prop) [d : Decidable P] :
      (if P then s.rc i else s.rc j) = s.rc (if P then i else j) := by
    by_cases h : P <;> simp [h]
  exact congrArg (fun t => ((s.cc x,s.cc y),s.rc k,t))
    (eq (s.M k x * s.M i y - s.M k y * s.M i x ≠ 0))

structure Branch (F : Type) [Field F] where
  s : Sheet F
  x : s.C
  y : s.C
  i : s.R
  j : s.R
  rows : List s.R
  tail : List (Edge s.C s.R)

namespace Branch
variable (g : Branch F)

def raw : (Grid F × Quad) × Data ℕ × Stream :=
  ((g.s.grid,(g.s.cc g.x,g.s.cc g.y),g.s.rc g.i,g.s.rc g.j),
   Reel.image 0 g.s.rc g.rows,g.s.items g.tail)
def cost : ℝ := (g.rows.length:ℝ)+1
def result (l : List g.s.R) :=
  g.s.items (l.map (TreeTransfer.spoke g.s.M g.x g.y g.i g.j) ++ g.tail)

theorem paid : Paid F raw (fun g => g.result g.rows) (cost (F := F)) := by
  apply Reel.linear (l := rows) (f := fun i => i.s.rc) (d := fun _ => 0) (r := result)
    (fun _ => by simp [cost]) (fun _ => by simp [cost]) Paid.input.snd.fst Paid.input.snd.snd
  let v := Fixed.var (F := F) (X := ((Grid F × Quad) × Data ℕ × Stream) × ℕ × Stream)
  let e := (v.fst.fst.fst.pair (v.fst.fst.snd.pair v.snd.fst)).seq fixed_emit
  apply ((fixed_push e v.snd.snd).paid _ (fun _ => le_rfl)).congr
  intro j
  simp only [raw,result,Sheet.items,List.map_cons,List.cons_append,image_cons,Sheet.spoke]

end Branch

end

/-! The support lists read by an expansion are determined by the previously set flags. Both sides are charged exactly to the new stars. -/
section

abbrev OutputData := Mem Bool × Stream
abbrev Request (F : Type) := (Arrays F × Quad) × OutputData

namespace Sheet
variable (s : Sheet F)

def mask (u : Finset s.C) (i : ℕ) := decide (i ∈ u.image s.cc)

omit [DecidableEq F] in
theorem mark (u : Finset s.C) (x : s.C) :
    s.mask (insert x u) = store (s.mask u) (s.cc x) true := by
  funext j
  by_cases h : j = s.cc x
  · simp [h,mask]
  · rw [store_other _ _ h];simp [mask,h]

def loose (u : Finset s.C) (v : s.C) := if v ∈ u then [] else s.D v

end Sheet

structure Expand (F : Type) [Field F] where
  p : Pair F
  i : p.s.R
  j : p.s.R
  used : Finset p.s.C
  tail : List (Edge p.s.C p.s.R)

namespace Expand
variable (g : Expand F)

def pin : Quad := ((g.p.s.cc g.p.x,g.p.s.cc g.p.y),g.p.s.rc g.i,g.p.s.rc g.j)
def raw : Request F := ((g.p.s.input,g.pin),g.p.s.mask g.used,g.p.s.items g.tail)
def make (v : g.p.s.C) (l : List (Edge g.p.s.C g.p.s.R)) : Branch F :=
  ⟨g.p.s,g.p.x,g.p.y,g.i,g.j,g.p.s.loose g.used v,l⟩
def add (v : g.p.s.C) :=
  attach g.p.s.M g.p.s.D g.p.x g.p.y g.i g.j g.used v
def right := g.make g.p.y g.tail
def left := g.make g.p.x (g.add g.p.y ++ g.tail)
def cost : ℝ := ((g.add g.p.x).length:ℝ)+(g.add g.p.y).length+1

def result : OutputData := (g.p.s.mask (insert g.p.x (insert g.p.y g.used)),g.p.s.items
  (⟨g.p.x,g.p.y,g.i,g.j⟩::(g.add g.p.x ++ g.add g.p.y ++ g.tail)))

theorem eq (v : g.p.s.C) :
    g.add v = (g.p.s.loose g.used v).map (TreeTransfer.spoke g.p.s.M g.p.x g.p.y g.i g.j) := by
  simp only [Sheet.loose,add,attach]
  split <;> rfl

theorem low : Budget (cost (F := F)) := by
  intro i
  simp [cost]
  positivity

theorem cap : g.right.cost ≤ g.cost ∧ g.left.cost ≤ g.cost := by
  simp [right,left,make,Branch.cost,cost,eq]

def fetch (z : Request F) (v : ℕ) :=
  if z.2.1 v then nil 0 else z.1.1.2 v

omit [DecidableEq F] in
theorem found (v : g.p.s.C) :
    fetch g.raw (g.p.s.cc v) = Reel.image 0 g.p.s.rc (g.p.s.loose g.used v) := by
  simp [fetch,raw,Sheet.input,Sheet.mask,g.p.s.cinj.eq_iff,g.p.s.column,Sheet.loose]
  split <;> simp

theorem fixed_fetch {v : Request F → ℕ} (h : Fixed F v) :
    Fixed F (fun z => fetch z (v z)) := by
  let a := Fixed.var (F := F) (X := Request F)
  exact (a.snd.fst.get h).branch (fixed_nil (.num 0)) (a.fst.fst.snd.get h)

end Expand

end

/-! Every newly inspected entry is associated with one new spoke. Only the heads of the two lists and the two membership flags require additional work. -/
namespace Expand

def join (w : Request F × Stream) : OutputData :=
  let p := w.1.1.2
  (store (store w.1.2.1 p.1.2 true) p.1.1 true,push p w.2)

theorem fixed_join : Fixed F (join (F := F)) := by
  let z := Fixed.var (F := F) (X := Request F × Stream)
  let p := z.fst.fst.snd
  exact ((z.fst.snd.fst.put p.fst.snd (.bit true)).put p.fst.fst (.bit true)).pair
    (fixed_push p z.snd)

theorem right_input : Paid F raw (fun g => g.right.raw) (cost (F := F)) := by
  let z := Fixed.var (F := F) (X := Request F)
  apply (((z.fst.fst.fst.pair z.fst.snd).pair
    ((fixed_fetch z.fst.snd.fst.snd).pair z.snd.snd)).paid raw low).congr
  intro g
  change ((g.p.s.grid,g.pin),fetch g.raw (g.p.s.cc g.p.y),g.p.s.items g.tail) = _
  rw [found]
  rfl

theorem left_input : Paid F raw (fun g => g.left.raw) (cost (F := F)) := by
  let z := Fixed.var (F := F) (X := Request F)
  have r := right_input.seq ((Branch.paid.pull (right (F := F))).mono (fun i => i.cap.1))
  apply ((((z.fst.fst.fst.pair z.fst.snd).pair
    (fixed_fetch z.fst.snd.fst.fst)).paid raw low).pair r).thenFixed
      (Fixed.var.fst.fst.pair (Fixed.var.fst.snd.pair Fixed.var.snd)) low |>.congr
  intro g
  change ((g.p.s.grid,g.pin),fetch g.raw (g.p.s.cc g.p.x),_) = _
  rw [found]
  unfold left make Branch.raw
  rw [eq]
  rfl

theorem paid : Paid F raw result (cost (F := F)) := by
  have x := left_input.seq ((Branch.paid.pull (left (F := F))).mono (fun i => i.cap.2))
  apply ((Paid.input.pair x).thenFixed fixed_join low).congr
  intro g
  simp only [join,raw,pin,Branch.result,left,make,result,Sheet.mark,Sheet.items,
    List.append_assoc,eq,Sheet.code,image_cons]
  rfl

end Expand

/-! When a pivot pair exists, charges for both star expansions can be paid out of the increase in the output length. -/
namespace Forest

def book (g : Forest F) (l : List g.Link) : OutputData :=
  (g.s.mask (g.trace l).1,g.s.items (g.trace l).2)
def emitted (g : Forest F) := g.book g.es
def flag (i : Spot F) := (atLink i).found.isSome
abbrev Hit (F : Type) [Field F] [DecidableEq F] := {i : Spot F // flag i = true}

def expand (h : Hit F) : Expand F :=
  let p := atLink h.val
  let r := p.found.get h.property
  let w := h.val.1.trace (back h.val)
  ⟨p,r.1,r.2,w.1,w.2⟩

theorem probe_hit (h : Hit F) :
    (atLink h.val).found = some ((expand h).i,(expand h).j) :=
  (Option.some_get h.property).symm

theorem built (g : Forest F) (p : g.Link) (l : List g.Link) (i j : g.s.R)
    (b : probe g.s.M g.s.D p.1 p.2 = some (i,j)) :
    g.trace (p::l) = (insert p.1 (insert p.2 (g.trace l).1),⟨p.1,p.2,i,j⟩ ::
      (attach g.s.M g.s.D p.1 p.2 i j (g.trace l).1 p.1 ++
       attach g.s.M g.s.D p.1 p.2 i j (g.trace l).1 p.2 ++ (g.trace l).2)) := by
  rcases p with ⟨x,y⟩
  unfold trace
  rw [build,b]

theorem expand_eq (h : Hit F) :
    (expand h).result = h.val.1.book (current h.val :: back h.val) := by
  let g := expand h
  have b := probe_hit h
  unfold book
  rw [built _ (current h.val) _ _ _ b]
  rfl

theorem expand_le (h : Hit F) : (expand h).cost ≤ spent work h.val := by
  have u := Pair.budget (atLink h.val)
  have b := probe_hit h
  rw [amount]
  apply le_add_of_nonneg_of_le (by linarith : 0 ≤ (atLink h.val).cost)
  unfold extra
  rw [built _ (current h.val) _ _ _ b]
  simp only [List.length_cons,List.length_append]
  change ((expand h).add (expand h).p.x).length + (((expand h).add (expand h).p.y).length:ℝ) + 1 ≤
    ((((expand h).add (expand h).p.x).length + ((expand h).add (expand h).p.y).length +
      (expand h).tail.length + 1 : ℕ):ℝ) - (expand h).tail.length
  push_cast
  linarith

theorem found : Paid F (source (book (F := F))) (fun i => (atLink i).answer) (spent work) :=
  (pairInput _).seq ((Pair.paid_probe.pull atLink).mono below)

theorem read_hit :
    Paid F (fun i : Hit F => source book i.val) (fun i => (expand i).raw)
      (fun i => spent work i.val) := by
  have k := ((found (F := F)).pull (fun i : Hit F => i.val)).snd
  apply ((Paid.input.fst.fst.pair (Paid.input.snd.fst.pair k)).pair
    Paid.input.snd.snd).congr
  intro i
  rw [Pair.answer,probe_hit i]
  rfl

/-! The active part of the transfer is computed by a single list traversal followed by no uncharged postprocessing. -/
theorem skip (i : Spot F) (h : flag i ≠ true) :
    i.1.book (back i) = i.1.book (current i :: back i) := by
  have b : (atLink i).found = none := by
    unfold flag at h
    cases e : (atLink i).found <;> simp_all
  unfold book trace
  unfold Pair.found atLink at b
  rcases p : current i with ⟨x,y⟩
  rw [p] at b
  rw [build,b]

theorem paid_build : Paid F raw emitted (cost (F := F)) := by
  apply metered (r := book)
  · have z : Fixed F (fun _ : Input F => emptyQuad) :=
      ((Fixed.num 0).pair (.num 0)).pair ((Fixed.num 0).pair (.num 0))
    apply (((Fixed.bit false).empty.pair (fixed_nil z)).paid raw budget).congr
    intro g
    simp [book,trace,build,Sheet.items]
    funext i
    simp [Sheet.mask]
  apply Paid.split (p := flag) low found.fst
  · exact (read_hit.seq ((Expand.paid.pull expand).mono expand_le)).congr expand_eq
  · exact Paid.input.snd.snd.congr (fun i => skip i.val i.property)

theorem both : Paid F raw (fun i => (i.emitted.2,i.assembled)) (cost (F := F)) :=
  paid_build.snd.pair paid_prepare

end Forest

/-! The proof index for a batch of rows. Inactive rows need a row handle and a list of column addresses, both supplied by the caller. -/
section

abbrev Many (F : Type) := Grid F × Mem (Data ℕ) × Data ℕ
abbrev Load (F : Type) := (Grid F × Index) × Many F
abbrev Job (F : Type) := Input F × Many F

theorem fixed_emptyQuad : Fixed F (fun _ : X => emptyQuad) :=
  ((Fixed.num 0).pair (.num 0)).pair ((Fixed.num 0).pair (.num 0))

structure Batch (F : Type) [Field F] where
  g : Forest F
  cover : ∃ e, TreeTransfer.Covers e g.s.M g.es
  Q : Type
  rc : Q → ℕ
  U : Q → g.s.C → F
  S : Q → List g.s.C
  grid : Grid F
  row : Mem (Data ℕ)
  rows : List Q
  entry : ∀ i v, grid (rc i) (g.s.cc v) = U i v
  list : ∀ i ∈ rows, row (rc i) = Reel.image 0 g.s.cc (S i)
  nodup : ∀ i, (S i).Nodup
  support : ∀ i v, v ∈ S i ↔ U i v ≠ 0

namespace Batch
variable (b : Batch F)
def ask (i : b.Q) : Ask F :=
  ⟨b.g,b.U i,b.grid (b.rc i),b.entry i,b.S i,b.nodup i,b.support i,b.cover⟩
def many : Many F := (b.grid,b.row,Reel.image 0 b.rc b.rows)
def raw : Job F := (b.g.raw,b.many)
def load : Load F := ((b.g.s.grid,b.g.assembled),b.many)
def add (i : b.Q) (a : TreeTransfer.Answer b.g.s.C b.g.s.R) : Quad :=
  ((b.g.s.cc a.x,b.g.s.cc a.y),b.rc i,b.g.s.rc a.row)
def hit (i : b.Q) := ((b.ask i).lookup (b.S i)).2.map (b.add i)
def hits (l : List b.Q) := Reel.image emptyQuad id (l.filterMap b.hit)
def work (l : List b.Q) := l.length + nnz l b.S
def cost : ℝ := b.g.cost + b.work b.rows
abbrev Spot (F : Type) [Field F] := Place (rows (F := F))

omit [DecidableEq F] in
theorem low : Budget (cost (F := F)) :=
  fun i => (Forest.budget i.g).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

def task (i : Spot F) := i.1.ask (current i)
def loop (i : Spot F) := (i.1.load,i.1.rc (current i),i.1.hits (back i))

omit [DecidableEq F] in
theorem spent_eq (i : Spot F) : spent work i = (task i).amount := by
  simp only [spent,work,task,Ask.amount,ask,nnz,List.length_cons,List.map_cons,List.sum_cons]
  push_cast
  ring

omit [DecidableEq F] in
theorem minCost : Budget (spent (l := rows (F := F)) work) := by
  intro i;rw [spent_eq];simp [Ask.amount]

theorem read : Paid F loop (fun j => (task j).raw) (spent (l := rows (F := F)) work) := by
  let z := Fixed.var (F := F) (X := Load F × ℕ × Stream)
  apply ((((z.fst.fst.fst.pair (z.fst.snd.fst.get z.snd.fst)).pair z.fst.fst.snd).pair
    (z.fst.snd.snd.fst.get z.snd.fst)).paid _ minCost).congr
  intro i
  simp only [loop,load,many]
  rw [i.1.list _ (current_mem i)]
  rfl

end Batch

end

end NR53.Transfer

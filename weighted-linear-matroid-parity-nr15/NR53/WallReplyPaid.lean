import NR53.WallCombineFee
import NR53.RatioPaid
import NR53.ShellAll
import NR53.WallGradeEquality
import NR53.TerminalIds
import NR53.TerminalCost
import NR53.TabBoth

/-! Convert each numerical search record to a two-entry column. Basis extraction moves handles to traces and never compares the represented vectors. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe

namespace RayBasis
open NR53.Shell NR53.Shell.Scene Reel
variable {m : ℕ} {U : ι → ℝ}

abbrev Candidate (F : Type) := Reel.Data ℕ × Sparse F
abbrev Candidates (F : Type) := Reel.Data (Candidate F)
def empty (F : Type) [Field F] : Candidate F := (Reel.nil 0,basePoint (false,0) 0)
def join (V : Mem (Sparse F)) (w : Token F) : Mixture F :=
  ((w.2.1.1,V w.2.1.2),w.2.2.1,V w.2.2.2)
def compress (V : Mem (Sparse F)) (w : Token F) : Candidate F :=
  (w.1,(join V w).combine)
def code (V : Mem (Sparse F)) (u : Ray F m) := compress V (tokenOf u)
def col (V : Mem (Sparse F)) (u : Ray F m) := (code V u).2
def keep (V : Mem (Sparse F)) (l : List (Ray F m)) := Ratio.basis (line ∘ col V) l
def candidates (V : Mem (Sparse F)) (l : List (Ray F m)) :=
  Reel.image (empty F) (code V) (keep V l)

theorem fixed_empty : Fixed F (fun _ : X => empty F) := by
  let z := (((Fixed.bit (F := F) (X := X) false).pair (.num 0)).pair (.lit 0))
  exact (fixed_nil (.num 0)).pair (z.pair z)

theorem fixed_compress {V : X → Mem (Sparse F)}
    {w : X → Token F} (a : Fixed F V) (b : Fixed F w) :
    Fixed F (fun i => compress (V i) (w i)) :=
  b.fst.pair (Mixture.fixed_combine
    ((b.snd.fst.fst.pair (a.get b.snd.fst.snd)).pair
      (b.snd.snd.fst.pair (a.get b.snd.snd.snd))))

variable (width : ι → ℕ) (V : ι → Mem (Sparse F))
    (l : ∀ i, List (Ray F (width i)))

theorem paid :
    Paid F (fun i => (V i,tokens (l i))) (fun i => candidates (V i) (l i))
      (fun i => Ratio.bill (l i).length) := by
  let Z := Mem (Sparse F) × Tokens F
  let z := Fixed.var (F := F) (X := Z × Token F)
  let a := fun i => (V i,tokens (l i))
  let U := fun i => Ratio.bill (l i).length
  have h : Budget U := fun i => Ratio.budget _
  have b : ∀ i, ((l i).length : ℝ) ≤ U i := by
    intro i
    unfold U Ratio.bill
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (Ratio.low _))
  have e : Paid F a (fun i => Reel.image (empty F) (code (V i)) (l i)) U := by
    have u := Reel.map (a := a) (l := l) (f := fun _ => tokenOf) (d := fun _ => emptyToken F)
      (e' := fun i => code (V i)) (m := fun _ x => x) h b Paid.input.snd fixed_empty
      (fixed_compress z.fst.fst z.snd) (fun _ _ _ => rfl)
    exact u.congr (fun i => by simp)
  exact e.seq (Ratio.paid_basis l (fun i => line ∘ col (V i)) (fun i => code (V i))
    (empty F) fixed_empty (Fixed.var.snd.seq fixed_line) (fun _ _ _ => rfl))

end RayBasis

/-! The selected records certify the static local tests at every positive depth. The case past the clock limit has no live direction. -/
section
open Static Static.Records Static.Records.Plan Static.Join

namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val

section

structure Screen where
  surface : d.Surface
  V : Mem (Sparse F)
  encoded : ∀ x, Codes d.s d.Z d.t d.a (V (NR53.Shell.addr x)) (d.unmasked x)

namespace Screen
variable {d} (g : d.Screen) {u : d.Ray}
abbrev list (k : ℕ) := g.surface.found k
abbrev col := RayBasis.col (m := d.m) g.V
abbrev chosen (k : ℕ) := RayBasis.keep g.V (g.list k)
abbrev panel (k : ℕ) := SelectionPass.panel d.support (d.output k) g.col (g.list k)

theorem available (p : 0 < k) (b : k ≤ d.b) :
    SelectionPass.Available d.s d.Z d.t d.a d.support (d.output k) g.col (g.list k)
      (localSupport univ d.H) k d.testAt := by
  constructor
  · intro x m
    let B := RayBasis.join g.V (NR53.Shell.Scene.tokenOf x)
    apply Mixture.Represents.codes (b := B) _ (g.surface.narrow p b m)
    rw [g.surface.direct_value p b m]
    exact Mixture.represents (b := B) (g.encoded x.2.1.2) (g.encoded x.2.2.2)
  · intro x m nz
    obtain ⟨l,t,e⟩ := g.surface.listed p b m nz
    obtain ⟨q,r,_⟩ := l.spec d.c d.cut d.valid
    exact ⟨q,r,t,e⟩
  · exact g.surface.detect p b

theorem selected (p : 0 < k) (b : k ≤ d.b) (m : u ∈ g.chosen k) :
    Packet.listed d.s d.Z d.t d.a d.H d.prev k (d.path u) ∧
    Codes d.s d.Z d.t d.a (g.col u) ((g.panel k).read (d.support u)) ∧
    (d.support u).card = k := by
  have v := g.available p b
  have x : u ∈ g.list k := (Ratio.selected_sub _ _).subset m
  have nz := (dual v.layout).independent.ne m
  refine ⟨(g.surface.listed p b x nz).1,?_,(v.ok m).2.1⟩
  rw [panel,v.lookup m]
  exact v.layout _ x

def row (k : ℕ) := if k ≤ d.b then g.panel k else Static.blank

theorem correct : CorrectAt d.s d.Z d.t d.a d.P d.H g.row := by
  intro k p _
  unfold row
  split
  · exact (g.available p ‹_›).valid
  · exact valid_blank d.c d.good d.bound d.hit d.cut (lt_of_not_ge ‹_›)

theorem ids (k : ℕ) :
    rowAt d.H g.row k =
    if k ≤ d.b then (g.chosen k).map d.support else [] := by
  unfold rowAt row
  split
  · split <;> rfl
  · rename_i u
    rw [ite_eq_right (show ¬k ≤ d.b from fun h => u (h.trans limit_le))]

end Screen

end

/-! The last entry of each owner stores its payload as a list of identifiers. Ties in the maximum stage are harmless because an accepted path is prefix closed with distinct keys. -/
section
open Terminal

section

structure Tickets where
  key : Fin d.n ⊕ d.W → ℕ
  items : Terminal.Map
  inj : ∀ x ∈ d.rows, ∀ y ∈ d.rows, key x.owner = key y.owner → x.owner = y.owner
  first : ∀ i : Fin d.m, (items i.val).1 = key (d.rows.get i).owner
  second : ∀ i : Fin d.m, (items i.val).2.1 = (d.rows.get i).index
  ids : ∀ i : Fin d.m, ∀ R, (d.rows.get i).support = some R →
    Addresses (items i.val).2.2 R

namespace Tickets
variable {d} (g : d.Tickets) (u : d.Ray)
def data : Terminal.Raw := (g.items,Reel.image 0 Fin.val u.1)
def result := Terminal.output (g.data u)
abbrev Valid (d : Task F) (u : d.Ray) (k : ℕ) :=
  Packet.listed d.s d.Z d.t d.a d.H d.prev k (d.path u)

theorem handle (h : i < (g.data u).2.1) :
    ∃ j : Fin d.m, d.rows.get j ∈ d.path u ∧
      Terminal.atRow (g.data u) i = g.items j.val := by
  change i < u.1.length at h
  refine ⟨u.1[i],List.mem_map_of_mem (List.getElem_mem h),?_⟩
  rw [Terminal.atRow,data,Reel.read_at h]

theorem address {p : d.R} (h : p ∈ d.path u) :
    ∃ i < (g.data u).2.1, (Terminal.atRow (g.data u) i).1 = g.key p.owner ∧
      (Terminal.atRow (g.data u) i).2.1 = p.index := by
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,b,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨i,b,by rw [Terminal.atRow,data,Reel.read_at b,g.first],by rw [Terminal.atRow,data,Reel.read_at b,g.second]⟩

variable {u}
theorem last_id (h : Valid d u k) {p : d.R} {R : Ξ} (m : p ∈ d.path u)
    (b : ∀ q ∈ d.path u, q.owner = p.owner → q.index ≤ p.index) (s : p.support = some R) :
    Addresses (Terminal.take (g.data u) (g.key p.owner)).2 R := by
  let a := g.data u
  obtain ⟨i,l,e,y⟩ := g.address u m
  have low := covers a l
  rw [show (Terminal.atRow a i).1 = _ from e,show (Terminal.atRow a i).2.1 = _ from y] at low
  obtain ⟨j,t,o,c⟩ := attained a (g.key p.owner) _ (lt_of_lt_of_le
    (table_pos d.c d.cut (h.1 _ m)) low)
  obtain ⟨r,v,w⟩ := g.handle u t
  change Terminal.atRow a j = _ at w
  rw [w,g.first] at o
  rw [w] at c
  have mp : p ∈ d.rows := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    exact d.rows.get_mem k
  have eq := g.inj _ (d.rows.get_mem r) _ mp o
  have hit : (d.rows.get r).index = p.index :=
    le_antisymm (b _ v eq) ((g.second r) ▸ (show p.index ≤ (g.items r.val).2.1 by rw [c];exact low))
  have z := h.2.1.unique v m eq hit
  change Addresses (upto a a.2.1 (g.key p.owner)).2 R
  rw [← c]
  exact g.ids r _ (z ▸ s)

end Tickets

end

/-! A selected trace has exactly one output cell for each member of its decoded support. No cost is assigned to a set operation. -/
namespace Tickets
variable {d} (g : d.Tickets) (u : d.Ray)
variable {u}

theorem position {p : d.R} (m : p ∈ d.path u) :
    ∃ i < (g.data u).2.1, (Terminal.ids (g.data u)).2 i =
      (Terminal.take (g.data u) (g.key p.owner)).2.2 (p.index-1) := by
  obtain ⟨i,h,a,b⟩ := g.address u m
  exact ⟨i,h,by rw [emitted _ h,Terminal.place,a,b]⟩

theorem atom (h : Valid d u k) (e : Fin d.n)
    (m : e ∈ (Records.Plan.extract (d.path u)).atoms) :
    ∃ i < (g.data u).2.1, (Terminal.ids (g.data u)).2 i = e.val := by
  obtain ⟨p,q,l⟩ := extract_atom.mp m
  obtain ⟨_,rfl⟩ := table_atom d.c d.cut (h.1 _ q) l
  have sel := g.last_id h (R := {e}) q (by
    intro y my own
    rw [← (table_atom d.c d.cut (h.1 _ my) (own.trans l)).2]) rfl
  obtain ⟨j,t,b⟩ := sel.member (show e ∈ ({e} : Ξ) by simp)
  rw [sel.length,card_singleton] at t
  obtain rfl : j = 0 := by omega
  obtain ⟨i,w,r⟩ := g.position q
  exact ⟨i,w,r.trans b⟩

theorem child (h : Valid d u k) (e : Fin d.n) (C : ↥(wallKids d.s d.Z d.t d.a d.H))
    (m : e ∈ (Records.Plan.extract (d.path u)).terminal C.val) :
    ∃ i < (g.data u).2.1, (Terminal.ids (g.data u)).2 i = e.val := by
  let a := Records.Plan.extract (d.path u)
  have v := extract_valid d.c d.cut h.1 h.2.1 h.2.2.1
  have l : 0 < a.count C.val := by
    by_contra! u
    have eq := Nat.eq_zero_of_le_zero u
    change e ∈ a.terminal C.val at m
    simp [terminal,eq] at m
  obtain ⟨p,r,o,eq⟩ := extract_max l
  have w : p.support ≠ none := by
    have z := (v.2 C.val C.property).2 l
    rw [← eq,extract_choose h.2.1 r o] at z
    exact z
  obtain ⟨R,s⟩ := Option.ne_none_iff_exists'.mp w
  change e ∈ a.terminal C.val at m
  rw [terminal,ite_eq_right l.ne',← eq,extract_choose h.2.1 r o,s] at m
  have z := g.last_id h r (fun _ mq fq => (extract_le mq (fq.trans o)).trans eq.ge) s
  obtain ⟨j,t,b⟩ := z.member (show e ∈ R from m)
  have hc := (d.order.kid_iff d.J).mp C.property
  have f := (table_child d.c d.cut (h.1 _ r) o).2.1
  rw [s] at f
  rw [z.length,(Records.saved d.c hc.1 (d.valid _ hc) f).2.1] at t
  obtain ⟨q,qm,qo,qi⟩ := extract_cover d.c d.cut h.1 h.2.1 (Nat.succ_pos j)
    (Nat.le_trans (Nat.succ_le_of_lt t) eq.le)
  obtain ⟨i,u,g'⟩ := g.position qm
  refine ⟨i,u,g'.trans ?_⟩
  rw [qo,qi,← o]
  exact b

theorem decode (h : Valid d u k) :
    Addresses (g.result u).2 (d.support u) := by
  apply Addresses.of_all
  · have num : (d.support u).card = k := (h.spec d.c d.cut d.valid).2.1
    rw [num,← h.2.2.2]
    change u.1.length = (u.1.map d.rows.get).length
    simp
  · intro x m
    rcases mem_union.mp m with p|w
    · exact g.atom h _ (directPart_iff.mp p).1
    obtain ⟨C,_,a⟩ := mem_biUnion.mp w
    exact g.child h x C a

end Tickets

end

end Task

/-! The emitted block carries the actual coordinate masks, sparse columns and traversable identifier lists. Empty depths and depths past the stopping threshold get empty arrays. -/
section

structure ReplyBook (F : Type) [Field F] [DecidableEq F] where
  d : Task F
  g : d.Screen
  t : d.Tickets

open NR53.Shell.Scene RayBasis
namespace ReplyBook
variable (z : ReplyBook F)
local notation "Δ" => Node z.d.n z.d.r z.d.N ⊕ Node z.d.n z.d.r z.d.N
local notation "Ξ" => UMP.Selection z.d.n

abbrev Out (F : Type) := Sheet F × Mem Ids
abbrev Cell (F : Type) := Reply F × Ids
def vacant (F : Type) [Field F] : Cell F := (silent F,0,fun _ => 0)
def absent (F : Type) [Field F] : Out F := (idle F,fun _ => (0,fun _ => 0))

def emit (m : Terminal.Map) (w : Candidate F) : Cell F :=
  let v := Terminal.output (m,w.1)
  ((v.1,w.2),v.2)

def answers (m : Terminal.Map) (w : Candidates F) : Out F :=
  let q := tabBoth (vacant F) 0 w.1 (fun i => emit m (Reel.read w i))
  ((w.1,q.1),q.2)

def kept (k : ℕ) := candidates z.g.V (z.g.list k)
def output (k : ℕ) := answers z.t.items (z.kept k)
def block : Block F := tabBoth (absent F) 1 z.d.b (fun i => z.output (i+1))

theorem cell (l : i < (z.g.chosen k).length) :
    let u := (z.g.chosen k)[i]
    ((z.output k).1.2 i,(z.output k).2 i) =
      (((z.t.result u).1,z.g.col u),(z.t.result u).2) := by
  intro u
  have le : i < (z.kept k).1 := l
  have e : Reel.read (z.kept k) i = RayBasis.code z.g.V u := Reel.read_at l
  simp only [output,answers,tabBoth,tabFrom,Nat.zero_le,true_and,zero_add,le,
    ite_true,Nat.sub_zero,e]
  rfl

theorem size (k : ℕ) : (z.output k).1.1 = (z.g.chosen k).length := rfl

theorem stage (p : 0 < k) (b : k ≤ z.d.b) :
    OnList z.d.s z.d.Z z.d.t z.d.a (z.output k).1
      ((z.g.chosen k).map z.d.support) (readRow z.g.row) ∧
    ∀ i < (z.output k).1.1, Lists (((z.output k).1.2 i).1) z.d.n ((z.output k).2 i) := by
  have main (i : ℕ) (h : i < (z.g.chosen k).length) :
      let u := (z.g.chosen k)[i]
      Relays z.d.s z.d.Z z.d.t z.d.a ((z.output k).1.2 i)
        (z.d.support u) (readRow z.g.row (z.d.support u)) ∧
      Lists (((z.output k).1.2 i).1) z.d.n ((z.output k).2 i) := by
    intro u
    obtain ⟨e,c,a⟩ := z.g.selected p b (show u ∈ z.g.chosen k from List.getElem_mem h)
    have q := z.t.decode e
    have ne : z.d.support u ≠ ∅ := card_pos.mp (p.trans_eq a.symm) |>.ne_empty
    rw [readRow,ite_eq_right ne,a,Task.Screen.row,ite_eq_left b,
      (Prod.mk.inj (z.cell h)).1,(Prod.mk.inj (z.cell h)).2]
    exact ⟨⟨q.mask,c⟩,q.indexed⟩
  refine ⟨⟨by rw [z.size,List.length_map],?_⟩,fun i h => (main i h).2⟩
  intro i h
  rw [List.getElem_map]
  exact (main i (by simpa using h)).1

theorem stored : StoresBlock z.d.s z.d.Z z.d.t z.d.a z.d.P z.d.H z.block := by
  have both (k : ℕ) (p : 0 < k) :
      OnList z.d.s z.d.Z z.d.t z.d.a (z.block.1 k) (rowAt z.d.H z.g.row k) (readRow z.g.row) ∧
      ∀ i < (z.block.1 k).1, Lists (((z.block.1 k).2 i).1) z.d.n (z.block.2 k i) := by
    rw [z.g.ids]
    by_cases b : k ≤ z.d.b
    · simpa only [block,tabBoth,tabFrom,show 1 ≤ k ∧ k < 1+z.d.b by omega,
        ite_true,true_and,show k-1+1 = k by omega,ite_eq_left b] using z.stage p b
    · simp [block,tabBoth,tabFrom,Nat.not_lt.mpr (show 1+z.d.b ≤ k by omega),
        b,absent,idle,OnList]
  exact ⟨⟨z.g.row,z.g.correct,fun k p _ => (both k p).1⟩,fun k p _ => (both k p).2⟩

end ReplyBook

end

/-! Time for the decoding loops. Each successful trace is read twice and also pays for the pointwise mask writes. -/
section
open NR53.Shell.Scene RayBasis
namespace ReplyBook
variable (z : ReplyBook F)
local notation "Δ" => Node z.d.n z.d.r z.d.N ⊕ Node z.d.n z.d.r z.d.N
local notation "Ξ" => UMP.Selection z.d.n

theorem fixed_vacant : Fixed F (fun _ : X => vacant F) :=
  fixed_silent.pair ((Fixed.num 0).pair (Fixed.num 0).empty)

theorem fixed_absent : Fixed F (fun _ : X => absent F) :=
  fixed_idle.pair ((Fixed.num 0).pair (Fixed.num 0).empty).empty

theorem paid_emit {T : ι → ℝ} (m : ι → Terminal.Map) (w : ι → Candidate F)
    (h : Budget T) (v : ∀ i, ((w i).1.1:ℝ) ≤ T i) :
    Paid F (fun i => (m i,w i)) (fun i => emit (m i) (w i)) T := by
  have p := Paid.input (F := F) (a := fun i => (m i,w i)) (T := T)
  have q := (p.fst.pair p.snd.fst).seq (Terminal.paid _ h v)
  exact (q.fst.pair p.snd.snd).pair q.snd

theorem paid_answers {T U : ι → ℝ} (m : ι → Terminal.Map) (w : ι → Candidates F)
    (h : Budget T) (q : Budget U) (v : ∀ i, ((w i).1:ℝ)*U i ≤ T i)
    (s : ∀ i j, j < (w i).1 → ((Reel.read (w i) j).1.1:ℝ) ≤ U i) :
    Paid F (fun i => (m i,w i)) (fun i => answers (m i) (w i)) T := by
  let a := fun i => (m i,w i)
  let n := fun i => (w i).1
  let b := fun j : Tick n => (a j.1,j.2.val)
  have h' : Budget (fun j : Tick n => U j.1) := fun _ => q _
  let f := fun i j => emit (m i) (Reel.read (w i) j)
  have z : Paid F a (fun i => tabBoth (vacant F) 0 (n i) (f i)) T := by
    refine Paid.tabBoth 0 h q 1 (by simpa using v) Paid.input.snd.fst
      (fixed_vacant.paid _ h) ?_
    let x := Fixed.var (F := F) (X := (Terminal.Map × Candidates F) × ℕ)
    exact ((x.fst.fst.pair (Reel.fixed_read x.fst.snd x.snd)).paid b h').seq
      (paid_emit _ _ h' (fun j => s _ _ j.2.isLt))
  exact (Paid.input.snd.fst.pair z.fst).pair z.snd

abbrev rounds := z.d.b
abbrev width := 2*z.g.surface.scene.size
def rate : ℝ := (z.d.b:ℝ)+1

theorem rate_min : Budget (rate (F := F)) := by intro i;simp [rate]

theorem fees (h : k ≤ z.rounds) (p : 0 < k) (m : i < (z.kept k).1) :
    ((Reel.read (z.kept k) i).1.1:ℝ) ≤ z.rate := by
  have f : i < (z.g.chosen k).length := m
  let u := (z.g.chosen k)[i]
  have e : Reel.read (z.kept k) i = RayBasis.code z.g.V u := Reel.read_at f
  rw [e]
  have a := (z.g.selected p h (show u ∈ z.g.chosen k from List.getElem_mem f)).1.2.2.2
  change (u.1.length:ℝ) ≤ z.rate
  rw [show u.1.length = k from (List.length_map ..).symm.trans a]
  exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one)

/-! One program builds all lists of a positive cut from the numerical surface, the sparse columns and the child record handles. -/
abbrev Stage (F : Type) [Field F] [DecidableEq F] := Tick (rounds (F := F))
abbrev Raw (F : Type) := (NR53.Shell.PortData F × ℕ) × Mem (Sparse F) × Terminal.Map
abbrev Ready (F : Type) := (NR53.Shell.Request.Output F × ℕ) × Mem (Sparse F) × Terminal.Map
def raw : Raw F := (z.g.surface.request.input,z.g.V,z.t.items)
def ready : Ready F := ((z.g.surface.request.out,z.rounds),z.g.V,z.t.items)
def initial (j : Stage F) := (j.1.ready,j.2.val)
def item (j : Stage F) := j.1.g.list (j.2.val+1)
def staged (j : Stage F) := (j.1.g.V,tokens (item j))

theorem bill_mono (h : i ≤ j) : Ratio.bill i ≤ Ratio.bill j := by
  unfold Ratio.bill Ratio.depth
  gcongr
  exact logFactor_mono (by omega)

end ReplyBook
end

end

end NR53.Ladder.Wall

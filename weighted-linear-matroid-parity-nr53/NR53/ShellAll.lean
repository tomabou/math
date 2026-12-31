import NR53.ShellGatePaid
import NR53.ShellGate
import NR53.ShellRays
import NR53.ShellUpper
import NR53.ReelMapPaid
import NR53.SumTab

/-! All terminal witnesses are read from the reverse index and the saved lower tape. Each output contains a row, two physical positions and a trace handle. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}

section
open NR53.Transfer NR53.Shell.Scene UMP.Shell.TreeTransfer.Twins
open UMP.Shell.TreeBasis
namespace Gate
variable (g : Gate F)

abbrev CodePick := Arc × Line
abbrev Picks := Data CodePick
def emptyPick : CodePick := ((0,0),noneLine)
def encode (q : Pick m) : CodePick := (edge addr q.1,word q.2)
def emit := Reel.image emptyPick encode g.probes

theorem fixed_empty : Fixed F (fun _ : X => emptyPick) :=
  ((Fixed.num 0).pair (.num 0)).pair fixed_noneLine

abbrev Vault := (Back × Lane) × Transfer.Marks
def vault : Vault := ((g.link.back,lane g.loc),Reel.image emptyMark id g.trials)
def recover (z : Vault × Transfer.Mark) : CodePick :=
  ((z.1.1.1 z.2.1.1 z.2.1.2).2.2,(z.1.1.2 z.2.2).2)

theorem fixed_recover : Fixed F recover := by
  let z := Fixed.var (F := F) (X := Vault × Transfer.Mark)
  exact (((z.fst.fst.fst.get z.snd.fst.fst).get z.snd.fst.snd).snd.snd).pair
    (z.fst.fst.snd.get z.snd.snd).snd

theorem reading (v : Transfer.Mark) (m : v ∈ g.trials) :
    (g.reconstruct v).map encode = some (recover (g.vault,v)) := by
  obtain ⟨x,y⟩ := g.hits v m
  obtain ⟨e,k,_⟩ := g.original (p := v.1) x
  obtain ⟨a,h⟩ := (g.atPort _).mp y
  have c : g.link.back v.1.1 v.1.2 =
      option emptyQuad (code (fun _ : Unit => 0) addr) (g.linkAt v.1) :=
    g.link.read v.1.1 v.1.2
  simp only [reconstruct,recover,vault,c,k,h,lane]
  rfl

theorem paid_emit : Paid F raw emit (cost (F := F)) := by
  have b : Paid F raw vault (cost (F := F)) := (paid_link.snd.pair paid_loc).pair paid_trials
  let T := fun i : Gate F => (2:ℝ)*i.cost
  have x : Budget T := fun i => one_le_mul_of_one_le_of_one_le (by norm_num) (low _)
  have h (i : Gate F) : (i.trials.length:ℝ) ≤ T i :=
    le_trans (by exact_mod_cast i.trial_bound : _ ≤ (2:ℝ)*i.s.size)
      (mul_le_mul_of_nonneg_left ((i.s.inner i.n).trans i.portions.1) (by norm_num))
  have a : Paid F vault emit T := by
    refine Reel.filterMap (D := fun _ => Transfer.Mark) (C := fun i => Pick i.s.m)
      (l := trials) (f := fun _ => id) (m := reconstruct) (e' := fun _ => encode)
      (d := fun _ => emptyMark) x h Paid.input.snd fixed_empty (.bit true) fixed_recover ?_
    exact fun i v m => i.reading v m
  exact b.seq (a.grow 2 (fun _ => by simp [T]))

end Gate
end

/-! Calculating the two output coefficients and joining the cached paths of one upper probe. -/
section
open NR53.Shell.Scene

structure Right (F : Type) [Field F] [DecidableEq F] where
  s : Scene F
  f : ℕ
  a : s.V → ℕ
  ok : s.Context a f

namespace Right
variable (i : Right F)

abbrev Raw (F : Type) := ((ℕ × ℕ) × Mem ℕ × Grid F × Paths) × Gate.Picks
abbrev Head (F : Type) := Raw F × Gate.CodePick
abbrev Rays (F : Type) := (F × ℕ) × (F × ℕ)
def obs (z : Head F) (x : ℕ) :=
  let key := z.1.1.2.1
  z.1.1.2.2.1 (key z.2.2.1) (key x)
def pair (z : Head F) : Rays F :=
  ((obs z z.2.1.1,z.2.1.2),(0-obs z z.2.1.2,z.2.1.1))
def path (z : Head F) :=
  readPath z.1.1.1.1 z.1.1.1.2 z.1.1.2.2.2 z.2.1.1 z.2.1.2

abbrev gate := i.s.gate i.f
def raw : Raw F :=
  (((i.s.m,i.s.topIndex i.f),i.s.key,i.s.grid,i.s.paths (i.s.topIndex i.f)),i.gate.emit)
def cost : ℝ := i.s.span
def probes : List (Gate.Pick i.s.m) := i.gate.probes
abbrev Spot (F : Type) [Field F] [DecidableEq F] := Σ a : Right F, {p // p ∈ a.probes}
def atPick (j : Spot F) : Head F := (j.1.raw,Gate.encode j.2.val)
def price (j : Spot F) := j.1.cost

theorem fixed_pair : Fixed F (pair (F := F)) := by
  let z := Fixed.var (F := F) (X := Head F)
  let key := z.fst.fst.snd.fst
  let v := z.snd.fst
  let t := z.fst.fst.snd.snd.fst.get (key.get z.snd.snd.fst)
  exact ((t.get (key.get v.fst)).pair v.snd).pair
    (((Fixed.lit 0).sub (t.get (key.get v.snd))).pair v.fst)

theorem fixed_path : Fixed F (path (F := F)) := by
  let z := Fixed.var (F := F) (X := Head F)
  exact fixed_readPath z.fst.fst.fst.fst z.fst.fst.fst.snd z.fst.fst.snd.snd.snd
    z.snd.fst.fst z.snd.fst.snd

theorem low : Budget (cost (F := F)) := fun i => by simp [cost,span]

theorem stored (j : Spot F) : path (atPick j) =
    Reel.image 0 Fin.val (j.1.s.tail j.1.f j.2.val.1.1 j.2.val.1.2) :=
  j.1.ok.saved_at (j.1.gate.genuine j.2.property).1

theorem joined (j : Spot F) :
    ((atPick j).2.2.2.1:ℝ) ≤ price j := by
  have h := (j.1.gate.genuine j.2.property).2.length
  have a := j.1.ok.high
  change (j.2.val.2.2.length:ℝ) ≤ (j.1.s.span:ℝ)
  rw [h]
  apply Nat.cast_le.mpr
  change 2*j.1.s.h+1-j.1.f-j.1.s.p ≤ j.1.s.h+1
  omega

theorem paid_one : Paid F atPick (fun j : Spot F =>
    tokenOf (j.1.s.highRay j.1.f j.2.val)) price := by
  have b : Budget (price (F := F)) := fun _ => low _
  have p := (Paid.input.snd.snd.snd.pair (fixed_path.paid atPick b)).seq
    (paid_concat _ _ b joined)
  apply (p.pair (fixed_pair.paid _ b)).congr
  intro j
  rw [stored]
  let q := j.2.val
  change (concat (Reel.image 0 Fin.val q.2.2) _,
    ((j.1.s.grid (j.1.s.port q.2.1) (j.1.s.port q.1.1),addr q.1.2),
    (0-j.1.s.grid (j.1.s.port q.2.1) (j.1.s.port q.1.2),addr q.1.1))) = _
  rw [concat_eq,j.1.s.token,j.1.s.token,zero_sub]
  rfl

end Right

end

/-! Low terminals use only the position list and the previously computed table of successful paths. -/
namespace Scene
variable (s : Scene F)

def bare : ℝ := s.size

theorem fixed_emptyToken : Fixed F (fun _ : X => emptyToken F) :=
  (fixed_nil (.num 0)).pair (((Fixed.lit 0).pair (.num 0)).pair ((Fixed.lit 0).pair (.num 0)))

abbrev LowRaw := Data ℕ × Lane
abbrev LowTurn (F : Type) [Field F] := Scene F × ℕ

def left (i : LowTurn F) : LowRaw := (i.1.points,lane (i.1.front i.2))
def leftCost (i : LowTurn F) := i.1.bare
def singleton (z : LowRaw × ℕ) : Token F :=
  let a := (z.1.2 z.2).2
  (a.2,(1,a.1),0,a.1)

theorem fixed_single : Fixed F (singleton (F := F)) := by
  let z := Fixed.var (F := F) (X := LowRaw × ℕ)
  let a := (z.fst.snd.get z.snd).snd
  exact a.snd.pair (((Fixed.lit 1).pair a.fst).pair ((Fixed.lit 0).pair a.fst))

omit [DecidableEq F] in
theorem bare_min : Budget (bare (F := F)) :=
  fun i => by unfold bare;exact_mod_cast i.pos

theorem left_paid :
    Paid F left (fun i : LowTurn F => tokens (i.1.fromLow i.2)) leftCost := by
  let z := Fixed.var (F := F) (X := LowRaw × ℕ)
  refine Reel.filterMap (I := LowTurn F) (D := fun i => i.1.V)
    (C := fun i => Ray F i.1.m) (l := fun i => positions i.1.m) (d := fun _ => 0)
    (f := fun _ => addr) (e' := fun _ => tokenOf)
    (m := fun i x => (i.1.front i.2 (addr x)).map (lowRay (F := F)))
    (fun i => bare_min i.1) ?_ Paid.input.fst fixed_emptyToken
    (z.fst.snd.get z.snd).fst fixed_single ?_
  · intro i;rw [Shell.size];exact le_rfl
  intro i x _
  simp only [singleton,left,lane]
  have aux (u : Option (Trail i.1.m)) :
      (u.map (lowRay (F := F))).map tokenOf =
      if (option noneLine word u).1 then
        some ((option noneLine word u).2.2,((1:F),(option noneLine word u).2.1),
          (0:F),(option noneLine word u).2.1)
      else none := by cases u <;> rfl
  exact aux _

end Scene

/-! Reading an upper terminal from the two saved tapes. This bound permits copying every selected prefix without an uncharged concatenation. -/
section
open NR53.Shell.Scene
namespace Right
variable (i : Right F)

def initial := (i.s.whole,i.f)
def final := tokens (i.s.fromHigh i.f)

abbrev In (F : Type) := Whole F × ℕ
abbrev Info (F : Type) := ((ℕ × ℕ) × Mem ℕ × Grid F × Paths) × Gate.Raw F

def atEnd (r : In F) : Info F :=
  let x := r.1.1.1.1.1
  let h := x.1.2.1
  let p := x.1.2.2
  let n := r.2-(h+1)
  let l := 2*h+1-r.2-p
  let page := r.1.2 n
  (((x.1.1,n),x.2.1.2,x.2.2.1,page.2),
    ((r.1.1.1.1,l,r.1.1.1.2 (p+l)),(r.1.1.2 l).1),page.1)

theorem fixed_end : Fixed F (atEnd (F := F)) := by
  let z := Fixed.var (F := F) (X := In F)
  let x := z.fst.fst.fst.fst.fst
  let h := x.fst.snd.fst
  let p := x.fst.snd.snd
  let n := z.snd.dec (h.inc (.num 1))
  let l := ((((Fixed.num 2).times h).inc (.num 1)).dec z.snd).dec p
  let d := z.fst.snd.get n
  let s := z.fst.fst.fst.fst.pair (l.pair (z.fst.fst.fst.snd.get (p.inc l)))
  exact ((x.fst.fst.pair n).pair (x.snd.fst.snd.pair (x.snd.snd.fst.pair d.snd))).pair
    ((s.pair (z.fst.fst.snd.get l).fst).pair d.fst)

theorem available : atEnd i.initial = (i.raw.1,i.gate.raw) := by
  have a := i.ok.lay.cap
  have b := i.ok.high
  have z := i.s.archived (n := i.s.topIndex i.f) (by unfold topIndex;omega)
  have c := i.s.read_tape (k := i.s.floorIndex i.f) (by unfold floorIndex;omega)
  let s := i.s
  let f := i.f
  change (((s.m,s.topIndex f),s.key,s.grid,(s.archive (s.topIndex f)).2),
    ((s.slice (s.floorIndex f),(s.tape (s.floorIndex f)).1),(s.archive (s.topIndex f)).1)) = _
  unfold s f
  rw [z,c]
  rfl

end Right
end

/-! The index assigned to each upper terminal is distinct. The entire set of terminals is charged a single traversal of the contact lists and quadratic work in the height per position. -/
namespace Scene
variable (s : Scene F)

section

def extra (k : ℕ) : ℝ := if s.p+k ≤ s.h then 0 else s.upperBill (s.topIndex (s.p+k))

variable {s} {a : s.V → ℕ}

theorem Context.weight (c : s.Context a f) :
    (s.gate f).cost ≤ s.upperBill (s.topIndex f) := by
  have h := c.high
  have b := c.lay.cap
  have t := s.ph
  have e : (s.gate f).band = s.band (s.riseAt (s.topIndex f)) := by
    change s.band (s.p+(2*s.h+1-f-s.p)) = _
    unfold riseAt Scene.high topIndex
    congr 1;omega
  rw [← Gate.breadth,e,upperBill,s.mass]
  change (s.size:ℝ) + _ + (s.links (s.topIndex f)).length + 1 ≤ _
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) s.size,
    Nat.cast_nonneg (α := ℝ) (s.band (s.riseAt (s.topIndex f))).length]

variable (s)
open Finset

theorem sum_extra {l : ℕ} (a : s.p+l ≤ 2*s.h+1-s.p) :
    ∑ i ∈ Finset.range l, s.extra (i+1) ≤ (8:ℕ)*s.time := by
  let r := (Finset.range l).filter (fun i => ¬s.p+(i+1) ≤ s.h)
  let v := fun i => s.topIndex (s.p+(i+1))
  have h : Set.InjOn v ↑r := by
    intro i b j c e
    simp only [Finset.mem_coe,r,mem_filter,mem_range] at b c
    unfold v topIndex at e
    omega
  have d : r.image v ⊆ Finset.range s.span := by
    intro j b
    obtain ⟨i,t,rfl⟩ := Finset.mem_image.mp b
    have := Finset.mem_range.mp (Finset.mem_filter.mp t).1
    rw [Finset.mem_range]
    unfold span v topIndex
    omega
  have e : ∑ i ∈ Finset.range l, s.extra (i+1) = ∑ i ∈ r.image v, s.upperBill i := by
    rw [Finset.sum_image h]
    unfold r
    rw [Finset.sum_filter]
    simp only [extra,ite_not,v]
  rw [e]
  exact (Finset.sum_le_sum_of_subset_of_nonneg d (fun i _ _ =>
    zero_le_one.trans (step_min (s,i)))).trans s.total_upper

end

/-! Selecting the correct terminal branch, reading only the saved numerical registers, and charging both witness extraction and path copies. -/
section

structure Question (F : Type) [Field F] where
  s : Scene F
  k : ℕ
  a : s.V → ℕ
  ok : s.Endpoint a k

namespace Question
variable (i : Question F)
def input := (i.s.whole,i.k)
def answer := tokens (i.s.rays i.k)
def low := i.s.p+i.k ≤ i.s.h

instance (i : Question F) : Decidable i.low := inferInstanceAs (Decidable (i.s.p+i.k ≤ i.s.h))

abbrev L (F : Type) [Field F] := {i : Question F // i.low}
abbrev R (F : Type) [Field F] := {i : Question F // ¬i.low}
def leftId (z : L F) : LowTurn F := (z.val.s,z.val.k)
def rightId (z : R F) : Right F :=
  ⟨z.val.s,z.val.s.p+z.val.k,z.val.a,z.val.ok.high z.property⟩

end Question

end

end Scene

/-! The complete numerical local search on the grade range requested by a wall. There is one deterministic program. Its input has only the size fields, scalar arrays, sparse contact list and requested length limit. -/
section
open NR53.Shell.Scene

structure Request (F : Type) [Field F] where
  s : Scene F
  limit : ℕ
  bound : s.p+limit ≤ 2*s.h+1-s.p
  grade : ℕ → s.V → ℕ
  valid : ∀ i, i < limit → s.Endpoint (grade (i+1)) (i+1)

namespace Request
variable (r : Request F)

abbrev Output (F : Type) := Mem (Tokens F)
def input := (r.s.raw,r.limit)
def loaded := (r.s.whole,r.limit)
def items (i : ℕ) := tokens (r.s.rays (i+1))
def out : Output F := tab (nil (emptyToken F)) r.limit r.items
abbrev Moment (F : Type) [Field F] := Tick (limit (F := F))
def ask (j : Moment F) : Question F :=
  ⟨j.1.s,j.2.val+1,j.1.grade (j.2.val+1),j.1.valid _ j.2.isLt⟩

theorem read {i : ℕ} (h : i < r.limit) : r.out i = r.items i := tab_in _ _ h

end Request

end

end NR53.Shell

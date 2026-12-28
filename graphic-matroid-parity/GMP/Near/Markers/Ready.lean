import GMP.Near.Markers.Sorted
import GMP.Common.Names
import GMP.Recover.Correction
import GMP.Structures.Generate
import GMP.Common.ThirdPoint

/-!
# Testing every raw position once

Trace its first unit up to the boundary of its innermost cut.
The boundary name is the last field in the window record.
The input library and its arrays are preserved.
-/

namespace GMP.Near.Markers

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Trail
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.Commit


abbrev Batch := ℕ × Library
abbrev Raw := Batch × ℕ
abbrev Label := ℕ × ℕ × ℕ

def value (z : Extract) : Run ℕ :=
  let w := Trail.point z
  (w.1.2,w.2)

theorem checkedValue : Checked Bit (fun z => keep z (value z)) := by
  have pre : Move Bit (fun z : Extract => (z.2,z)) := by certify_cost
  have post : Move Bit (fun z : Label × Library × ℕ => ((z.2.1,z.1),z.2.2)) :=
    by certify_cost
  have same : (fun z => keep z (value z)) =
      (fun z => let w := Trail.point z
                (((w.1.1,z.2),w.1.2),w.2)) := by
    funext z
    obtain ⟨L,i,j,f⟩ := z
    rw [value,Trail.point_eq]
    rfl
  rw [same]
  exact .output (.input pre (.frame Trail.point_checked)) post

def seed (z : Raw) : Label :=
  let y := packet (z.1.2.1,z.2)
  (y.1,innermost (z.1.2,z.2),y.2.2.2.1+1)

def seedCode : Formula Bit seed := by fixed_formula

def endpointAt (z : Raw × Label) := value (z.1.1.2,z.2)
def read := Fixed.pass seedCode.run endpointAt

theorem checkedRead : Checked Bit (fun z => keep z (read z)) := by
  have pre : Move Bit (fun z : Raw × Label =>
      ((z.1.1.1,z.1.2),z.1.1.2,z.2)) := by certify_cost
  have post : Move Bit (fun z : (ℕ × ℕ) × Extract =>
      (((z.1.1,z.2.1),z.1.2),z.2.2)) := by certify_cost
  exact checkedCompute seedCode (checkedFocus pre post (fun _ => rfl) checkedValue)

def passed (z : Raw) :=
  let u := seed z
  endpoint z.1.2 u.1 u.2.1 u.2.2

theorem read_spec : ∃ C : ℕ, ∀ z, (read z).1 = passed z ∧
    (read z).2 ≤ C*(1+z.1.2.2.1) := by
  obtain ⟨A,a⟩ := point_price
  obtain ⟨B,b⟩ := seedCode.bounded
  refine ⟨A+B+1,fun z => ?_⟩
  have w := a z.1.2 (seed z).1 (seed z).2.1 (seed z).2.2
  rw [read,Fixed.pass,Cost.bind,seedCode.value,endpointAt,value]
  refine ⟨?_,?_⟩
  · rw [show seed z = ((seed z).1,(seed z).2.1,(seed z).2.2) from rfl]
    rw [point_eq]
    rfl
  have := b z
  rw [Nat.add_mul,Nat.add_mul]
  have := Nat.mul_le_mul_left B (show 1 ≤ 1+z.1.2.2.1 by omega)
  exact (Nat.add_le_add_right (Nat.add_le_add (b z) w) _).trans (by omega)

end GMP.Near.Markers

/-! # Generating the static window records from the frozen library -/

namespace GMP.Near.Markers

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Trail
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.Commit

open GMP.Structures.Generation

attribute [local irreducible] read passed

def blank : Radix.Key := (0,0,0,0)

def classify (z : Raw × ℕ) : Radix.Key :=
  let s := seed z.1
  let g := s.2.2-1
  let k := z.1.1.1
  let i := s.2.1
  let c := Panels.Ancestry.cut z.1.1.2.1.2.2 i
  if decide (z.1.2=0) || decide (s.1=0) || decide (i=0) || decide (z.2=0)
       || decide (g ≤ k) || decide (2*k+1 < g) then blank
  else (2*k+1-g,c.start,c.stop,z.2)

def classifyCode : Formula Bit classify := by fixed_formula [seedCode]

def print (z : Raw) := Cost.bind (read z) fun v => Cost.bind (classifyCode.run (z,v)) ret
def marker (s : Batch) (i : ℕ) := classify ((s,i),passed (s,i))
def prepare (z : Raw) := keep z.1 (print z)
def generate (s : Batch) := Cost.bind (Cost.size s.2.1.1) fun n => fill prepare blank (n,s)

theorem checkedPrint : Checked Bit (fun z => keep z (print z)) :=
  Replay.checkedVia checkedRead classifyCode

theorem checkedPrepare : Checked Bit prepare :=
  .output checkedPrint (.split .fst .arg)

theorem checkedGenerate : Checked Bit generate := by
  certify_cost [fill_checked (by certify_cost : Scalar Bit Radix.Key) checkedPrepare blank]

theorem prepares : ∃ C : ℕ, ∀ s, Calls prepare s s.2.1.1.size (marker s) (C*(1+s.2.2.1)) := by
  obtain ⟨A,run⟩ := read_spec
  obtain ⟨B,r⟩ := classifyCode.bounded
  refine ⟨A+B+2,?_⟩
  intro s i _
  obtain ⟨eq,time⟩ := run (s,i)
  dsimp only at time
  have w := r ((s,i),passed (s,i))
  have := Nat.mul_le_mul_left B (show 1 ≤ 1+s.2.2.1 by omega)
  simp only [prepare,print,Cost.bind,eq,ret,Reduction.ArrayCode.keep,classifyCode.value]
  refine ⟨rfl,?_⟩
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem generate_spec : ∃ C : ℕ, ∀ s,
    let z := generate s
    z.1.1 = s ∧ Reads z.1.2 s.2.1.1.size (marker s) ∧
    z.2 ≤ C*(1+s.2.2.1)*(s.2.1.1.size+1) := by
  obtain ⟨A,run⟩ := prepares
  refine ⟨A+12,fun s => ?_⟩
  obtain ⟨same,seen,time⟩ := (run s).spec blank
  simp only [generate,Cost.bind,Cost.size]
  refine ⟨same,seen,?_⟩
  rw [Nat.mul_succ _ s.2.1.1.size,Nat.mul_comm _ s.2.1.1.size]
  have h : A*(1+s.2.2.1)+7 ≤ (A+12)*(1+s.2.2.1) := by rw [Nat.add_mul]; omega
  have := Nat.mul_le_mul_left s.2.1.1.size h
  have := Nat.mul_le_mul_left (A+12) (show 1 ≤ 1+s.2.2.1 by omega)
  omega

end GMP.Near.Markers

/-!
# The corresponding cuts form pairwise disjoint windows at each rank
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Search.Cuts.Family
open GMP.Near.Markers (marker)

namespace Boundary

variable {R : ℕ → Node n m} {u₀ v₀ : Node n m} {w₀ : Near.Radix.Key} {p₀ : h.Peak}
attribute [local irreducible] FrozenChart.charts


def window (h : FrozenChart G s t k a) (R : ℕ → Node n m) (d i : ℕ) : Near.Radix.Key :=
  let e := Ancestry.cut h.charts (h.CutId i)
  (d,e.start,e.stop,num (R i))

def Admits (h : FrozenChart G s t k a) (R : ℕ → Node n m) (w : Near.Radix.Key) :=
  w = Near.Markers.blank ∨ ∃ d i, h.MarkerAt d i ∧ d < k+1 ∧ w = window h R d i

theorem inside (w : h.MarkerAt d i) (x : Node n m) :
    Near.Markers.hit (window h R d i) (d,(Ancestry.raw h.charts (num x)).rank) ↔
      x ∈ h.members i :=
  and_iff_right rfl |>.trans (h.contains_raw w.1 x)

theorem empty (k : ℕ) (L : Library) :
    marker (k,L) 0 = Near.Markers.blank := by
  simp [marker,Near.Markers.classify]

theorem sleeve (lib : Trail.Valid h L) (x : Node n m) :
    Near.Markers.seed ((k,L),num x) =
      (Probe.symbol (h.code x).1,(h.family.cursor k (.raw x)).1,h.level x+1) := by
  have eq := (h.charts_ready.raw_info (GMP.Search.Names.bound x)).1
  rw [Near.Markers.seed,innermost,lib.source,packet_at]
  exact Prod.ext rfl (Prod.ext (eq.trans (h.recorded.raw x)) rfl)

theorem cursor (nz : (h.family.cursor k (.raw u₀)).1 ≠ 0) :
    ∃ i, h.family.keep k i ∧ h.exposedHere i u₀ ∧
      (h.family.cursor k (.raw u₀)).1 = h.CutId i := by
  have ne : (h.family.chain k (.raw u₀)).Nonempty := by
    by_contra no
    exact nz (congrArg Prod.fst (cursor_blank (not_nonempty_iff_eq_empty.mp no)))
  obtain ⟨hi,mx⟩ := h.at_raw.mp (min'_mem _ ne)
  refine ⟨_,hi,⟨mx,?_⟩,congrArg Prod.fst (cursor_nonempty ne)⟩
  exact fun j child hit => (h.before hi child).not_ge (min'_le _ j
    (h.at_raw.mpr ⟨(h.mem_children.mp child).1,hit⟩))

end Boundary
end GMP.Panels.FrozenChart

/-! # Every nonempty record displays an actual boundary name -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Search.Cuts.Family
open GMP.Near.Markers (marker)

namespace Boundary

variable {R : ℕ → Node n m} {u₀ v₀ : Node n m} {w₀ : Near.Radix.Key} {p₀ : h.Peak}
attribute [local irreducible] FrozenChart.charts


def name (h : FrozenChart G s t k a) (L : Library) (x : Node n m) :=
  Trail.endpoint L (Probe.symbol (h.code x).1) (h.family.cursor k (.raw x)).1 (h.level x+1)

def Active (h : FrozenChart G s t k a) (L : Library) (x : Node n m) :=
  Probe.symbol (h.code x).1 ≠ 0 ∧ (h.family.cursor k (.raw x)).1 ≠ 0 ∧
    name h L x ≠ 0 ∧ k < h.level x ∧ h.level x ≤ 2*k+1

open scoped Classical

theorem seen (lib : Trail.Valid h L) (x : Node n m) :
    marker (k,L) (num x) =
      if Active h L x then
        let c := Ancestry.cut h.charts (h.family.cursor k (.raw x)).1
        (2*k+1-h.level x,c.start,c.stop,name h L x)
      else Near.Markers.blank := by
  have src : L.1.2.2 = h.charts := congrArg (fun z => z.2.2) lib.source
  simp only [marker,Near.Markers.classify,Near.Markers.passed,sleeve lib,src,
    Nat.add_sub_cancel,Active,name,Bool.or_eq_true,decide_eq_true_eq,(positive x).ne',
    false_or]
  split
  · symm; apply ite_eq_right; omega
  symm; apply ite_eq_left; omega

theorem named (lib : Trail.Valid h L) (gate : h.Passage R)
    (live : Active h L u₀) :
    ∃ d i, h.MarkerAt d i ∧ d < k+1 ∧ marker (k,L) (num u₀) = window h R d i := by
  obtain ⟨i,keep,here,pos⟩ := cursor live.2.1
  obtain ⟨v,first⟩ : ∃ v, (h.code u₀).1 = some v := by
    cases e : (h.code u₀).1 with
    | some v => exact ⟨v,rfl⟩
    | none => exact (live.1 (by rw [e]; rfl)).elim
  have full : h.BoundaryName R i u₀ (name h L u₀) := by
    have hit := (h.single lib gate keep here first).2.2.1
    rw [Trail.point_eq] at hit
    rw [name,first,pos]
    exact hit
  obtain ⟨eq,day⟩ := full.resolve_left live.2.2.1
  have lt := live.2.2.2.1
  have bound := live.2.2.2.2
  refine ⟨2*k+1-h.level u₀,i,⟨keep,by omega⟩,by omega,?_⟩
  rw [seen lib,ite_eq_left live]
  simp only [window,pos,eq]

end Boundary
end GMP.Panels.FrozenChart

/-! # Overlap at the same rectangle implies identity -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Search.Cuts.Family
open GMP.Near.Markers (marker)

namespace Boundary

variable {R : ℕ → Node n m} {u₀ v₀ : Node n m} {w₀ : Near.Radix.Key} {p₀ : h.Peak}
attribute [local irreducible] FrozenChart.charts


theorem admits (lib : Trail.Valid h L) (gate : h.Passage R)
    (hi : i < Tree.capacity n m) :
    Admits h R (marker (k,L) i) := by
  by_cases v : i = 0
  · exact .inl (v ▸ empty _ _)
  let x := GMP.Search.Names.decode n m i
  have e : num x = i := num_decode (Nat.pos_of_ne_zero v) hi
  rw [← e]
  by_cases on : Active h L x
  · exact .inr (named lib gate on)
  exact .inl ((seen lib x).trans (ite_eq_right on))

def radix (n m k : ℕ) := 6*Tree.capacity n m+k+1

theorem Admits.range (e : Admits h R w₀) : Near.Radix.Fits (radix n m k) w₀ := by
  unfold Near.Radix.Fits radix
  rcases e with rfl|⟨d,i,v,lt,rfl⟩
  · simp only [Near.Markers.blank]
    omega
  have bounds := h.charts_ready.bounds (h.cut_lt v.1)
  have finish : (Ancestry.cut h.charts (h.CutId i)).stop < 6*Tree.capacity n m := bounds.2
  have start := bounds.1.trans finish
  have pos := GMP.Search.Names.bound (R i)
  dsimp only [window]
  omega

theorem Admits.clear {v : Near.Radix.Key} (e : Admits h R w₀) (f : Admits h R v) :
    Near.Markers.overlap w₀ v := by
  intro eq first last
  rcases e with rfl|⟨d,i,a,_,rfl⟩
  · exact (Nat.not_lt_zero _ last).elim
  rcases f with rfl|⟨c,j,b,_,rfl⟩
  · change d = 0 at eq
    have p := a.gap
    omega
  change d = c at eq
  subst c
  have sub := (h.contains_wall a.1 b.1).mp ⟨first,last⟩
  rw [a.nested b sub]

theorem mem_window {d' : ℕ} (e : h.MarkerAt d i)
    (f : h.MarkerAt d' j) (mem : u₀ ∈ h.members i)
    (hit : Near.Markers.hit (window h R d' j) (d,(Ancestry.raw h.charts (num u₀)).rank)) :
    d' = d ∧ j = i := by
  have eq : d' = d := hit.1
  subst d'
  exact ⟨rfl,f.shared e ((inside f _).mp hit) mem⟩

end Boundary
end GMP.Panels.FrozenChart

/-!
# A total boundary map which the static table realizes

There can be cuts without a departing high label. Assign a fixed
fallback to such cuts. Every nonzero second unit is unaffected.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Search.Cuts.Family
open GMP.Near.Markers (marker)

namespace Boundary

variable {R : ℕ → Node n m} {u₀ v₀ : Node n m} {w₀ : Near.Radix.Key} {p₀ : h.Peak}
attribute [local irreducible] FrozenChart.charts

open scoped Classical

def Issued (h : FrozenChart G s t k a) (R : ℕ → Node n m) (L : Library) (d i : ℕ) :=
  ∃ j < Tree.capacity n m, marker (k,L) j = window h R d i

def Enrolled (h : FrozenChart G s t k a) (R : ℕ → Node n m) (L : Library) (i : ℕ) :=
  ∃ d, h.MarkerAt d i ∧ Issued h R L d i

noncomputable def names (h : FrozenChart G s t k a) (R : ℕ → Node n m) (L : Library)
    (i : ℕ) :=
  if Enrolled h R L i then R i else GMP.Search.Names.decode n m 1

theorem last_day (hi : h.family.keep k i) : h.day i ≤ 2*k+1 := by
  unfold day
  rw [(h.frame.date.records _ hi.1).1]
  have := h.past _ (h.frame.date.member hi.1)
  omega

theorem enroll (lib : Trail.Valid h L) (on : h.Switch u₀ i) (first : (h.code u₀).1 = some v₀)
    (pos : (h.family.cursor k (.raw u₀)).1 = h.CutId i)
    (w : Trail.endpoint L (num v₀) (h.CutId i) (h.level u₀+1) = num (R i))
    (day : h.base i + h.level u₀ = h.day i) :
    Enrolled h R L i := by
  have bound : h.level u₀ ≤ 2*k+1 := by have := last_day on.2.2.1; omega
  have eq : name h L u₀ = num (R i) := by rw [name,first,pos]; exact w
  have live : Active h L u₀ := by
    refine ⟨?_,?_,eq ▸ (positive _).ne',on.2.1,bound⟩
    · rw [first]; exact (positive _).ne'
    rw [pos]; exact (h.family.cid_pos k i).ne'
  refine ⟨2*k+1-h.level u₀,⟨on.2.2.1,by omega⟩,num u₀,GMP.Search.Names.bound _,?_⟩
  rw [seen lib,ite_eq_left live]
  simp only [pos,eq,window]

theorem indexed (lib : Trail.Valid h L) (gate : h.Passage R) :
    h.IndexedBy (names h R L) := by
  intro J j x scan high
  obtain ⟨i,v,on,first,pos⟩ := h.scan_switch lib scan high
  obtain ⟨_,real,key,repr⟩ := h.single lib gate on.2.2.1 on.2.2.2 first
  rw [Trail.point_eq] at real key repr
  refine ⟨i,num v,_,on,.inr ⟨v,rfl,h.direct_origin on.2.2.1 on.2.2.2 first⟩,real,?_,?_⟩
  · rcases key with nil|⟨w,day⟩
    · exact .inl nil
    have filled := enroll lib on first pos w day
    exact .inr ⟨by rw [names,ite_eq_left filled]; exact w,day⟩
  rw [h.switched lib on,repr]
  exact congrArg (· + _) (funext fun u => (Trail.unitOf_name v u).symm)

end Boundary
end GMP.Panels.FrozenChart

/-!
# Every current candidate has its required marker in the static table
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Search.Cuts.Family
open GMP.Near.Markers (marker)

namespace Boundary

variable {R : ℕ → Node n m} {u₀ v₀ : Node n m} {w₀ : Near.Radix.Key} {p₀ : h.Peak}
attribute [local irreducible] FrozenChart.charts

open GMP.Near.Markers (Responds)
open GMP.Structures.Generation (Reads)

variable {m₀ : Near.Markers.Table} {A : Near.Markers.Records}


def header (n m k : ℕ) : Near.Markers.Header :=
  (Tree.capacity n m,radix n m k,Time.width (Tree.capacity n m))

theorem row_eq (lib : Trail.Valid h L) (seen : Reads A L.1.1.size (marker (k,L)))
    {i : ℕ} (hi : i < Tree.capacity n m) :
    Near.Markers.record ((header n m k,A),i) = marker (k,L) i := by
  have size : L.1.1.size = Tree.capacity n m := by rw [lib.source]; exact h.stores.size
  simp [Near.Markers.record,seen.2 i (hi.trans_eq size.symm)]

theorem proper (lib : Trail.Valid h L) (gate : h.Passage R)
    (seen : Reads A L.1.1.size (marker (k,L))) :
    Near.Markers.Proper (header n m k,A) := by
  constructor
  · intro i hi
    rw [row_eq lib seen hi]
    exact (admits lib gate hi).range
  · have w : 2*Tree.capacity n m ≤ 2^Time.width (Tree.capacity n m) :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    exact lt_of_lt_of_le (by unfold header Tree.capacity; dsimp only; omega) w
  intro i hi j hj
  rw [row_eq lib seen hi,row_eq lib seen hj]
  exact (admits lib gate hi).clear (admits lib gate hj)

structure Prepared (h : FrozenChart G s t k a) (R : ℕ → Node n m) (L : Library)
    (m₀ : Near.Markers.Table) : Prop where
  valid : Near.Markers.Accurate m₀
  header : m₀.1.1 = Boundary.header n m k
  shows : ∀ i < Tree.capacity n m, Near.Markers.row m₀ i = marker (k,L) i
  library : Trail.Valid h L
  gate : h.Passage R

theorem Prepared.amount (p : Prepared h R L m₀) : Near.Markers.count m₀ = Tree.capacity n m :=
  congrArg Prod.fst p.header

theorem Prepared.limit (p : Prepared h R L m₀) : Near.Markers.depth m₀ = Time.width (Tree.capacity n m) :=
  congrArg (fun z : Near.Markers.Header => z.2.2) p.header

theorem Prepared.Read (p : Prepared h R L m₀) (w : h.MarkerAt d i) (x : u₀ ∈ h.members i)
    {r : ℕ} (law : Responds m₀ (d,(Ancestry.raw h.charts (num u₀)).rank) r) :
    r = num (names h R L i) := by
  unfold names
  split
  next yes =>
    obtain ⟨d',v,j,hj,e⟩ := yes
    obtain rfl : d' = d := v.unique w
    have eq := (p.shows j hj).trans e
    have res := law.found j (hj.trans_eq p.amount.symm)
      (by rw [eq]; exact (inside w _).mpr x)
    rw [res,eq]
    rfl
  next miss =>
    rw [num_decode (by decide) (by unfold Tree.capacity; omega)]
    apply law.absent
    intro j hj
    have small := hj.trans_eq p.amount
    rw [p.shows j small]
    intro hit
    rcases admits p.library p.gate small with nil|⟨d',l,v,_,eq⟩
    · rw [nil] at hit
      exact Nat.not_lt_zero _ hit.2.2
    have z := eq ▸ hit
    obtain ⟨rfl,rfl⟩ := mem_window w v x z
    exact miss ⟨_,w,j,small,eq⟩

end Boundary
end GMP.Panels.FrozenChart

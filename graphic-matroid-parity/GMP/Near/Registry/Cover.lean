import GMP.Near.Markers.Terminal
import GMP.Near.Markers.Price
import GMP.Near.Fixed.Many
import GMP.Near.Replay.Read

/-!
# A bounded list of third points for every contact depth

There are two candidate terminal names per pivot day. Use a zero
rank on the non-shell slots, so their answers too are independent
of future pivot days.
-/

namespace GMP.Near.Registry

open GMP.Queries.Digit GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Markers
open GMP.Near.Markers.Anchors GMP.Near.Fixed


abbrev Tools := Markers.Table × Array Panels.Ancestry.RawAt
abbrev Input := Tools × Archive
abbrev Staff := Tools × Journal
abbrev Slot := Staff × ℕ
abbrev Candidates := Array ℕ
abbrev Header := ℕ × ℕ × ℕ

def length (a : Header) := (a.2.1+1)*(2*a.2.2)
def count (x : Staff) := length x.2.1.1
def countCode : Formula Bit count := by fixed_formula

def point (z : Journal × Position) :=
  let k := z.1.1.1.2.1
  let cap := z.1.1.1.1
  let i := line k z.2.1 z.2.2.1 z.2.2.2
  let p := (stamp (z.1.1,i)).1
  if decide (z.2.2.1 = 0) || decide (p = office cap z.2.1 0) then 0 else terminal z

def pointCode : Formula Bit point := by fixed_formula [stampCode,terminalCode]

def question (z : Slot) : Markers.Query :=
  let span := 2*z.1.2.1.1.2.2
  let i := z.2%span
  let d := z.2/span
  let j := i/2
  let b := i%2
  let r := point (z.1.2,j,d,b)
  let e := z.1.1.2[r]?.getD (0,0,0)
  (d,e.2.2)

def questionCode : Formula Bit question := by fixed_formula [pointCode]

def retrieve (z : Slot × Markers.Query) := Markers.get (z.1.1.1.1,z.2)
def answer := Fixed.pass questionCode.run retrieve
def candidates := Fixed.many countCode answer

theorem checkedRetrieve : Checked Bit (fun z => keep z (retrieve z)) := by
  have pre : Move Bit (fun z : Slot × Markers.Query =>
      ((z.1.1.1.2,z.1.1.2,z.1.2),z.1.1.1.1,z.2)) := by certify_cost
  exact checkedFocus pre (w := fun z => ((((z.2.1,z.1.1),z.1.2.1),z.1.2.2),z.2.2))
    (by certify_cost) (fun _ => rfl) checkedGet

theorem checkedAnswer : Checked Bit (fun z => keep z (answer z)) :=
  checkedCompute questionCode checkedRetrieve

theorem checkedCandidates : Checked Bit (fun z => keep z (candidates z)) :=
  checkedMany countCode checkedAnswer

attribute [local irreducible] Markers.get

theorem answer_eq (z : Slot) :
    (answer z).1 = (Markers.get (z.1.1.1,question z)).1 := by
  simp only [answer,Fixed.pass,Cost.bind,questionCode.value,retrieve]

theorem answer_cost : ∃ C : ℕ, ∀ z : Slot, Accurate z.1.1.1 →
    (answer z).2 ≤ C*(depth z.1.1.1+1) := by
  obtain ⟨A,b⟩ := get_spec
  obtain ⟨B,c⟩ := questionCode.bounded
  refine ⟨A+B+1,?_⟩
  intro z ok
  have := c z
  have := (b ok (question z)).2
  simp only [answer,Fixed.pass,Cost.bind,questionCode.value,retrieve]
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_add B,Nat.mul_one]
  omega

end GMP.Near.Registry

namespace GMP.Near.Registry

open GMP.Queries.Digit GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Markers
open GMP.Near.Markers.Anchors GMP.Near.Fixed

variable {k cap w i j d q r : ℕ} {M : Markers.Table} {X : Tools}


def indexed (x : Registry.Input × Sparse) := candidates (x.1.1,x.1.2,x.2)
def assign := Fixed.pass (fun x : Registry.Input => Anchors.compute x.2) indexed

theorem checkedAssign : Checked Bit (fun x => keep x (assign x)) :=
  checkedPass (checkedRight Anchors.checked) (by
    exact .output (.input .assoc checkedCandidates) (.split .unassoc .arg))

structure Filled (x : Registry.Input) (a : Candidates) : Prop where
  size : a.size = length x.2.1
  entries : ∃ s : Sparse,
    Maximum.State stamp x.2 (dims x.2).2 (dims x.2).1 s ∧
    ∀ i < length x.2.1,
      load a i = (Markers.get (x.1.1,question ((x.1,x.2,s),i))).1

attribute [local irreducible] Anchors.compute answer Markers.get

private theorem price {A B C t k b cost : ℕ}
    (p : cost ≤ A*(t*spines k+1) + (B+(k+1)*(2*t)*(C*(b+1)+7))+1) :
    cost ≤ (A+B+C+8)*((k+1)*(2*t)+1)*(b+1) := by
  have le : t*spines k ≤ (k+1)*(2*t) := by
    unfold spines
    nlinarith
  have := Nat.mul_le_mul_left A le
  generalize (k+1)*(2*t) = x at *
  generalize t*spines k = y at *
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at *
  rw [← Nat.mul_assoc x C b,Nat.mul_comm x C] at p
  omega

theorem spec : ∃ C : ℕ, ∀ x : Registry.Input, Markers.Accurate x.1.1 →
    Filled x (assign x).1 ∧ (assign x).2 ≤ C*(length x.2.1+1)*(depth x.1.1+1) := by
  obtain ⟨A,anchors⟩ := Anchors.spec
  obtain ⟨B,many⟩ := Fixed.many_spec countCode answer
  obtain ⟨C,bound⟩ := answer_cost
  refine ⟨A+B+C+8,?_⟩
  intro x h
  obtain ⟨ok,cost⟩ := anchors x.2
  let s := (Anchors.compute x.2).1
  let y : Staff := (x.1,x.2,s)
  let P := fun i v => v = (Markers.get (x.1.1,question (y,i))).1
  obtain ⟨size,entries,fee⟩ := many y P (C*(depth x.1.1+1))
    (fun i _ => ⟨answer_eq _,bound _ h⟩)
  change (candidates y).2 ≤ B + length x.2.1*(C*(depth x.1.1+1)+7) at fee
  simp only [assign,Fixed.pass,Cost.bind,indexed]
  refine ⟨⟨size,s,ok,entries⟩,?_⟩
  exact price (t := x.2.1.2.2) (k := x.2.1.2.1) (A := A) (B := B) (C := C) (b := depth x.1.1) (Nat.add_le_add_right (Nat.add_le_add cost fee) _)

end GMP.Near.Registry

/-! # A read in the candidate list is a query about one fixed day -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Near.Markers.Anchors
open GMP.Near.Markers
open GMP.Queries
open Scene.Day

open GMP.Near.Registry
open GMP.Near.Replay (slot_lt)
open GMP.Reduction.ArrayCode (load)

namespace EntryList

variable {T : h.Itinerary} {out : Axis.Tape} {w cap : ℕ} {C : Scene.Day.Cell k}
  {J K : h.Peak} {Z : Positions (Row n m)} {s₀ : Cost.Sparse}
  {β : Fin 2} {R : ℕ → Node n m} {M : Near.Markers.Table}
  {B : h.Bag} {ε : Bool} {ℓ : Tracks.Ledger G}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts

def source (h : FrozenChart G s t k a) (M : Near.Markers.Table) (out : Axis.Tape) (w : ℕ) :
    Near.Registry.Input := ((M,h.charts.2),PeakScan.archive h out w)

def row (w d i : ℕ) := office (2*w) d i

theorem row_lt (hd : d ≤ k) (hi : i < 2*w) : row w d i < (k+1)*(2*w) :=
  Anchors.inside (Nat.lt_succ_of_le hd) hi

theorem parts (hj : j < w) (β : Fin 2) :
    row w d (Near.Replay.slot j β)/(2*w) = d ∧ row w d (Near.Replay.slot j β)%(2*w) = Near.Replay.slot j β ∧
      Near.Replay.slot j β/2 = j ∧ Near.Replay.slot j β%2 = β.val := by
  have lt := slot_lt hj β
  have pos : 0 < 2*w := by omega
  unfold row office
  rw [Nat.mul_comm d,Nat.mul_add_div pos,Nat.div_eq_of_lt lt,Nat.mul_add_mod,Nat.mod_eq_of_lt lt]
  unfold Near.Replay.slot
  omega

def visit (h : FrozenChart G s t k a) (out : Axis.Tape) (w : ℕ) (s₀ : Cost.Sparse)
    (j d : ℕ) (β : Fin 2) :=
  Near.Registry.point ((PeakScan.archive h out w,s₀),j,d,β.val)

theorem ask (hj : j < w) :
    question (((M,h.charts.2),PeakScan.archive h out w,s₀),row w d (Near.Replay.slot j β)) =
      (d,(Ancestry.raw h.charts (visit h out w s₀ j d β)).rank) := by
  obtain ⟨a,b,c,e⟩ := parts (d := d) hj β
  simp only [question,show (PeakScan.archive h out w).1.2.2 = w from rfl,a,b,c,e]
  rfl

theorem zero (j : ℕ) : visit h out w s₀ j 0 β = 0 := by
  simp [visit,Near.Registry.point]

theorem shell (log : T.Recorded w out) (hj : j < w)
    (Y : ((T.spot j).view ε).Day (T.rows j)) {z : Fin k}
    (grp : (Y.sheet.slot (.inl (β,z))).group = .inl J) :
    visit h out w s₀ j (z.val+1) β =
      Anchors.terminal ((PeakScan.archive h out w,s₀),j,z.val+1,β.val) := by
  have eq := (PeakScan.fields log hj Y (.inl (β,z))).1
  rw [grp] at eq
  have cell : (Anchors.stamp (PeakScan.archive h out w,
      Anchors.line k j (z.val+1) β.val)).1 = office (Tree.capacity n m) j (h.topID J) := eq
  have ne : office (Tree.capacity n m) j (h.topID J) ≠ office (Tree.capacity n m) j 0 :=
    fun e => (h.id_pos J).ne' (Nat.add_left_cancel e)
  simp only [visit,Near.Registry.point,show (PeakScan.archive h out w).1.2.1 = k from rfl,
    show (PeakScan.archive h out w).1.1 = Tree.capacity n m from rfl,cell]
  simp [ne]

end EntryList
end GMP.Panels.FrozenChart

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Trail GMP.Panels.Commit
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}

open GMP.Near.Markers.Anchors
open GMP.Near.Markers
open GMP.Queries
open Scene.Day

open GMP.Near.Registry
open GMP.Near.Replay (slot_lt)
open GMP.Reduction.ArrayCode (load)

namespace EntryList

variable {T : h.Itinerary} {out : Axis.Tape} {w cap : ℕ} {C : Scene.Day.Cell k}
  {J K : h.Peak} {Z : Positions (Row n m)} {s₀ : Cost.Sparse}
  {β : Fin 2} {R : ℕ → Node n m} {M : Near.Markers.Table}
  {B : h.Bag} {ε : Bool} {ℓ : Tracks.Ledger G}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts

variable {xs ys : Candidates}
attribute [local irreducible] Near.Markers.get


theorem read (ok : Filled (source h M out w) xs) (hd : d ≤ k) (hi : i < 2*w) :
    ∃ s₀, PeakScan.Complete h out w s₀ ∧
      load xs (row w d i) = (Near.Markers.get (M,question (((M,h.charts.2),
        PeakScan.archive h out w,s₀),row w d i))).1 := by
  obtain ⟨s,good,all⟩ := ok.entries
  exact ⟨s,good,all _ (row_lt hd hi)⟩

theorem valid (p : Boundary.Prepared h R L M) (ok : Filled (source h M out w) xs)
    (hi : i < Near.Registry.length (Tree.capacity n m,k,w)) :
    load xs i < Tree.capacity n m := by
  obtain ⟨s,_,all⟩ := ok.entries
  have e := all i hi
  change load xs i = (Near.Markers.get (M,question (((M,h.charts.2),PeakScan.archive h out w,s),i))).1 at e
  obtain ⟨_,law⟩ := Near.Markers.get_spec
  rw [e]
  generalize question _ = q
  have result := (law p.valid q).1
  by_cases yes : ∃ j < Near.Markers.count M, Near.Markers.hit (Near.Markers.row M j) q
  · obtain ⟨j,hj,u⟩ := yes
    rw [result.found j hj u]
    have small := hj.trans_eq p.amount
    rw [p.shows j small]
    rcases Boundary.admits p.library p.gate small with empty|⟨d,i,a,b,v⟩
    · rw [empty]
      change 0 < Tree.capacity n m
      unfold Tree.capacity
      omega
    rw [v]
    exact GMP.Search.Names.bound _
  push Not at yes
  rw [result.absent yes]
  unfold Tree.capacity
  omega

theorem matching (flight : T.Travels ε B ℓ) (log : T.Recorded ℓ.time out)
    (p : Boundary.Prepared h R L M) (ok : Filled (source h M out ℓ.time) xs)
    (hj : j < ℓ.time) (Y : ((T.spot j).view ε).Day (T.rows j))
    (needs : (T.spot j).SideNeeds Y d i β) :
    load xs (row ℓ.time d (Near.Replay.slot j β)) = num (Boundary.names h R L i) := by
  have ab := needs
  obtain ⟨z,J,eq,grp,_⟩ := ab
  subst d
  obtain ⟨s₀,good,e⟩ := read ok (Nat.succ_le_of_lt z.isLt) (slot_lt hj β)
  obtain ⟨a,x,b,c⟩ := PeakScan.window flight log good hj Y needs
  rw [e,ask hj,shell log hj Y grp,c]
  obtain ⟨_,law⟩ := Near.Markers.get_spec
  exact p.Read a b (law p.valid _).1

theorem covers (flight : T.Travels ε B ℓ) (log : T.Recorded ℓ.time out)
    (p : Boundary.Prepared h R L M) (ok : Filled (source h M out ℓ.time) xs)
    (hd : d ≤ k) (use : i ∈ B.demand d) :
    ∃ r < 2*ℓ.time, load xs (row ℓ.time d r) = num (Boundary.names h R L i) := by
  rw [← flight.stop] at use
  suffices all : ∀ j ≤ ℓ.time, i ∈ (T.spot j).demand d →
      ∃ r < 2*ℓ.time, load xs (row ℓ.time d r) = num (Boundary.names h R L i) from
    all _ le_rfl use
  intro j
  induction j with
  | zero => simp [flight.start,Bag.empty_demand]
  | succ j ih =>
    intro hj present
    have lt : j < ℓ.time := hj
    by_cases old : i ∈ (T.spot j).demand d
    · exact ih lt.le old
    obtain ⟨Y,step⟩ := flight.step j lt
    rw [step] at present
    obtain ⟨β,needs⟩ := (T.spot j).side_needs Y hd (mem_sdiff.mpr ⟨present,old⟩)
    exact ⟨_,slot_lt lt β,matching flight log p ok lt Y needs⟩

end EntryList
end GMP.Panels.FrozenChart

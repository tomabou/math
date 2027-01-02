import NR53.PackBoard
import NR53.ForceScope
import NR53.SlimGauge

/-! The preimage counters detect exactly the groups containing a row. All remaining groups have a unique nonpivot. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset

section
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}

section

def center (R : Hubs D H) (i : Fin x.n) := R.hub (R.ofAxis i)

structure Ready (x : Board) {D : Skew.Family F (Fin x.n) U} (R : Hubs D H)
    (S : Set H) : Prop where
  index : x.2 = preimages (readOwner x.1) x.n
  owner : ∀ i : Fin x.n, x.owner i.val = (center R i).val
  live : ∀ i : Fin x.n, x.live i.val = true ↔ R.ofAxis i ∈ S
  small : Slim R (fun i => x.row i.val)
  tip : Function.Injective R.tip

theorem center_eq : center R i = center R j ↔ R.ofAxis i = R.ofAxis j :=
  ⟨fun h => by simpa [center,R.own] using congrArg R.ofAxis h,congrArg R.hub⟩

@[simp] theorem center_hub (a : H) : center R (R.hub a) = R.hub a := by
  rw [center,R.own]

namespace Ready
variable (h : Ready x R S)
include h

theorem head (i : Fin x.n) : x.isHead i.val = true ↔ center R i = i := by
  rw [Board.isHead,h.owner,decide_eq_true_eq,Fin.val_inj]

theorem at_center (i : Fin x.n) :
    x.live (center R i).val = x.live i.val ∧ x.busy (center R i).val = x.busy i.val := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [h.live,h.live,center,R.own]
  · rw [Board.busy,Board.busy,h.owner,h.owner,show center R (center R i) = center R i from center_hub _]

theorem busy (i : Fin x.n) :
    x.busy i.val = true ↔ ∃ j : Fin x.n, R.ofAxis j = R.ofAxis i ∧ x.row j.val = true := by
  have e (j : Fin x.n) : readOwner x.1 j.val = x.owner i.val ↔
      R.ofAxis j = R.ofAxis i ∧ x.row j.val = true := by
    change (if x.row j.val then x.owner j.val else x.n) = _ ↔ _
    rw [h.owner,h.owner]
    cases x.row j.val
    · simp [Ne.symm (center R i).isLt.ne]
    simp [Fin.val_inj,center_eq]
  have t := preimages_spec (readOwner x.1) x.n (x.owner i.val)
  rw [Board.busy,decide_eq_true_eq,h.index]
  constructor
  · intro v
    obtain ⟨k,q⟩ := t.valid _ v
    exact ⟨⟨_,k⟩,(e _).mp (of_decide_eq_true q)⟩
  · rintro ⟨j,m⟩
    obtain ⟨k,q,_⟩ := t.all j.val j.isLt (decide_eq_true ((e j).mpr m))
    exact Nat.zero_lt_of_lt q

theorem dark (b : x.busy i.val = false) (j : Fin x.n) (v : R.ofAxis j = R.ofAxis i) :
    x.row j.val = false := by
  rw [← Bool.not_eq_true]
  exact fun g => Bool.false_ne_true (b.symm.trans ((h.busy i).mpr ⟨j,v,g⟩))

end Ready

end

/-! The same integer addresses name ordinary pairs, pivots and shared directions. Their inverse maps are reads from the tables. -/
section

namespace Board
variable (x : Board)
def pos := x.listed_shared.atId
def name := x.listed_hubs.atId
def sideTip := x.listed_pure.atId

def twin (b : Fin x.pure.1 × Bool) := if b.2 then
  x.owner (x.sideTip b.1).val else (x.sideTip b.1).val
end Board

namespace Ready
variable (h : Ready x R S) {a : Fin x.shared.1}
include h

theorem solid (j : Fin x.shared.1) :
    R.ofAxis (x.pos j) ∈ S ∧ x.busy (x.pos j).val = true := by
  rw [← h.live]
  exact Bool.and_eq_true_iff.mp (x.listed_shared.hit j)

theorem fanName (j : Fin x.shared.1) :
    x.leader (center R (x.pos j)).val = true := by
  rw [Board.leader,Board.actual,(h.head (center R (x.pos j))).mpr (center_hub _),
    (h.at_center _).1,(h.at_center _).2,h.live _ |>.mpr (h.solid j).1,(h.solid j).2]
  rfl

def ownerId (h : Ready x R S) (j : Fin x.shared.1) : Fin x.hubs.1 :=
  ⟨back x.hubs (x.owner (x.pos j).val),by
    rw [h.owner]; exact (x.listed_hubs.address (h.fanName j)).1⟩

theorem named (j : Fin x.shared.1) : x.name (h.ownerId j) = center R (x.pos j) := by
  apply Fin.ext
  rw [Board.name,x.listed_hubs.label,ownerId]
  dsimp only
  rw [h.owner]
  exact (x.listed_hubs.address (h.fanName j)).2

theorem lone (j : Fin x.pure.1) :
    R.ofAxis (x.sideTip j) ∈ S ∧ x.busy (x.sideTip j).val = false ∧
      x.sideTip j ≠ center R (x.sideTip j) := by
  have u : x.simple (x.sideTip j).val = true := x.listed_pure.hit j
  simp only [Board.simple,Bool.and_eq_true,Bool.not_eq_true',h.live,and_assoc] at u
  refine ⟨u.1,u.2.1,fun t => ?_⟩
  exact Bool.false_ne_true (u.2.2.symm.trans ((h.head _).mpr t.symm))

theorem other (j : Fin x.pure.1) (e : R.ofAxis i = R.ofAxis (x.sideTip j))
    (q : i ≠ center R (x.sideTip j)) : i = x.sideTip j := by
  obtain ⟨_,_,_,z⟩ := h.small.pair (h.dark (h.lone j).2.1)
  exact (z i e q).trans (z _ rfl (h.lone j).2.2).symm

def endpoints (_h : Ready x R S) (j : Fin x.pure.1 × Bool) :=
  if j.2 then center R (x.sideTip j.1) else x.sideTip j.1

theorem value (j : Fin x.pure.1 × Bool) : (h.endpoints j).val = x.twin j := by
  simp only [endpoints,Board.twin,h.owner]
  split <;> rfl

theorem pure_col (j : Fin x.pure.1 × Bool) : x.row (h.endpoints j).val = false := by
  apply h.dark (h.lone j.1).2.1
  simp [endpoints,center,R.own,apply_ite R.ofAxis]

end Ready

end

/-! Pure pairs are represented by their single nonpivot identifier. Their two coordinates are unique, and no pure coordinate occurs in the shared block. -/
namespace Ready
variable (h : Ready x R S)

section

include h
theorem pair_center (j : Fin x.pure.1 × Bool) :
    R.ofAxis (h.endpoints j) = R.ofAxis (x.sideTip j.1) := by
  simp [endpoints,center,R.own,apply_ite R.ofAxis]

theorem simple_cover (r : R.ofAxis i ∈ S) (d : x.busy i.val = false) :
    ∃ j, h.endpoints j = i := by
  obtain ⟨u,e,v,k⟩ := h.small.pair (h.dark d)
  have b : x.busy u.val = false := by
    rw [← Bool.not_eq_true,h.busy,e,← h.busy,d]
    decide
  have t : center R u = center R i := center_eq.mpr e
  have s : x.simple u.val = true := by
    simp only [Board.simple,Bool.and_eq_true,Bool.not_eq_true',h.live,b,e]
    refine ⟨⟨r,trivial⟩,?_⟩
    rw [← Bool.not_eq_true,h.head,t]
    exact Ne.symm v
  obtain ⟨a,rfl⟩ := x.listed_pure.onto _ s
  by_cases g : i = center R i
  · exact ⟨(a,true),t.trans g.symm⟩
  exact ⟨(a,false),(k i rfl g).symm⟩

theorem separate (i : Fin x.shared.1) (j : Fin x.pure.1 × Bool) :
    x.pos i ≠ h.endpoints j := by
  have e := (h.solid i).2
  intro p
  rw [h.busy,p,h.pair_center,← h.busy,(h.lone j.1).2.1] at e
  contradiction

theorem uni_center {u v : Fin x.pure.1}
    (e : R.ofAxis (x.sideTip u) = R.ofAxis (x.sideTip v)) : u = v := by
  apply x.listed_pure.inj
  apply h.other v e
  rw [← center_eq.mpr e]
  exact (h.lone u).2.2

theorem ends : Function.Injective h.endpoints := by
  rintro ⟨u,b⟩ ⟨v,c⟩ t
  have p := congrArg R.ofAxis t
  rw [h.pair_center,h.pair_center] at p
  have := h.uni_center (u:=u) (v:=v) p
  subst v
  cases b <;> cases c
  · rfl
  · exact ((h.lone u).2.2 t).elim
  · exact ((h.lone u).2.2 t.symm).elim
  · rfl

end

/-! One compact fan covers the whole required domain with the exact ticket and axis assignments used by both the ordinary and two-gate solvers. -/
section

include h
def fan (h : Ready x R S) : Fan (Fin x.n) (Fin x.shared.1) (Fin x.hubs.1) where
  pos := x.pos
  inj := x.listed_shared.inj
  row i := x.row (x.pos i).val
  side i := (h.ownerId i,x.isHead (x.pos i).val)

def owners (_h : Ready x R S) :=
  Sum.elim (fun j => center R (x.sideTip j)) x.name

theorem shared_away (u : Fin x.pure.1) (j : Fin x.hubs.1) :
    center R (x.sideTip u) ≠ x.name j := by
  have p : x.leader (x.name j).val = true := x.listed_hubs.hit j
  have v : x.busy (x.name j).val = true := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp p).1).2
  intro w
  rw [← w,(h.at_center _).2,(h.lone u).2.1] at v
  contradiction

theorem owner_inj : Function.Injective h.owners := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (h.uni_center (center_eq.mp e))
  · exact (h.shared_away _ _ e).elim
  · exact (h.shared_away _ _ e.symm).elim
  · exact congrArg Sum.inr (x.listed_hubs.inj e)

theorem scope : Scope R h.fan h.endpoints h.owners S := by
  refine ⟨?_,?_,?_,h.owner_inj,h.tip⟩
  · intro i
    constructor
    · intro m
      cases e : x.busy i.val
      · exact .inr (h.simple_cover m e)
      · exact .inl (x.listed_shared.onto i (Bool.and_eq_true_iff.mpr ⟨(h.live _).mpr m,e⟩))
    · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
      · exact (h.solid _).1
      rw [h.pair_center]
      exact (h.lone j.1).1
  · intro j
    change (center R (x.pos j),decide (x.pos j = center R (x.pos j))) =
      (x.name (h.ownerId j),x.isHead (x.pos j).val)
    rw [h.named]
    congr 1
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,h.head,eq_comm])
  · intro i b
    change (center R (h.endpoints (i,b)),decide (h.endpoints (i,b) = center R (h.endpoints (i,b)))) =
      (center R (x.sideTip i),b)
    rw [center_eq.mpr (h.pair_center _)]
    cases b
    · exact Prod.ext rfl (decide_eq_false (h.lone i).2.2)
    · exact Prod.ext rfl (decide_eq_true rfl)

end

end Ready

/-! Scalar records for both ordinary and two-gate arrays. The address supplied here is the position inside the corresponding row or column table. -/
section

namespace Board
variable (x : Board)

def entry (c : Mem ℕ) (j : ℕ) :=
  let i := x.shared.2 j
  (c i,x.row i,2 * back x.hubs (x.owner i) + leg (x.isHead i))

def sharedData (c : Mem ℕ) := tab (0,false,0) x.shared.1 (x.entry c)
def pureKey (k : ℕ) :=
  let j := x.pure.2 (k/2)
  if k%2 = 1 then x.owner j else j
def pureData (c : Mem ℕ) := tab 0 (2*x.pure.1) (fun k => c (x.pureKey k))
def unitTest (i : ℕ) := !x.live i && !x.isHead i
def units := enumerate x.unitTest x.n
def loom (g : Grid F) : Rack.Loom F :=
  (((x.shared.1,x.hubs.1,x.pure.1,x.units.1),g,
    x.sharedData id,x.pureData id,x.units.2))

theorem listed_units : Listed x.units (fun i : Fin x.n => x.unitTest i.val = true) :=
  listed _ fun _ => Iff.rfl

end Board

namespace Ready
variable (h : Ready x R S)

theorem record (c : Mem ℕ) (j : Fin x.shared.1) :
    x.sharedData c j.val =
      (c (h.fan.pos j).val,h.fan.row j,2*(h.fan.side j).1.val+leg (h.fan.side j).2) := by
  rw [Board.sharedData,tab_in _ _ j.isLt]; rfl

theorem pair_key (i : Fin x.pure.1) (b : Bool) :
    x.pureKey (2*i.val+leg b) = (h.endpoints (i,b)).val := by
  rw [h.value]
  cases b <;> simp [Board.pureKey,leg,Board.twin,Board.sideTip,x.listed_pure.label,
    show (2*i.val+1)/2=i.val by omega,show (2*i.val+1)%2=1 by omega]

theorem pair_entry (c : Mem ℕ) (i : Fin x.pure.1) (b : Bool) :
    x.pureData c (2*i.val+leg b) = c (h.endpoints (i,b)).val := by
  have t : 2*i.val+leg b < 2*x.pure.1 := by
    have := i.isLt
    cases b <;> simp only [leg,ite_true,Bool.false_eq_true,ite_false] <;> omega
  rw [Board.pureData,tab_in _ _ t,h.pair_key]

include h
theorem outside {i : Fin x.n} : x.unitTest i.val = true ↔
    R.ofAxis i ∉ S ∧ i ≠ center R i := by
  simp only [Board.unitTest,Bool.and_eq_true, Bool.not_eq_true',← Bool.not_eq_true,h.live,h.head]
  exact and_congr_right (fun _ => not_congr eq_comm)

end Ready

end

end

/-! Charge all address lookups under a fixed numbering, including the two separate endpoint slots of each pure pair. Identity numbering needs no lookup array. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {X : Type} {l t : X → Ids} {p : X → Board} {i : X → ℕ}
variable (a : I → Board) (b : Budget T) (m : ∀ i, ((a i).n:ℝ) ≤ T i)
  (q : I → X) {c : X × ℕ → ℕ} (r : Fixed F c)

include b m
theorem pay_units : Paid F a (fun i => (a i).units) T := by
  have z := Fixed.var (F:=F) (X:=Board)
  have v := Fixed.var (F:=F) (X:=Board × ℕ)
  exact z.fst.fst.fst.enumerate
    ((v.fst.fst.snd.get v.snd).snd.fst.neg.both (fixed_at v.fst v.snd).neg) _ b m

include r
theorem pay_records : Paid F (fun i => (q i,a i))
    (fun i => (a i).sharedData (fun j => c (q i,j))) T := by
  let Y := (X × Board) × Ids × Mem ℕ
  have v := Fixed.var (F:=F) (X:=Y)
  have u := Fixed.var (F:=F) (X:=Y × ℕ)
  have j := u.fst.snd.fst.snd.get u.snd
  have o := u.fst.fst.snd.fst.snd.get j
  have w := u.fst.snd.snd.get o.fst
  have k := ((Fixed.num 2).times w).inc (o.fst.eq j).ofBool
  have f := ((u.fst.fst.fst.pair j).seq r).pair (o.snd.snd.pair k)
  have y := pay_back (pay_hubs (F:=F) a b m) b (fun i =>
    (Nat.cast_le.mpr (a i).listed_hubs.le).trans (m i))
  have z := (Paid.input (a:=fun i => (q i,a i))).pair (Paid.input.snd.seq ((pay_shared a b m).pair y))
  exact z.seq (v.snd.fst.fst.payTab ((Fixed.num 0).pair ((Fixed.bit false).pair (.num 0)))
    f _ b (fun i => (Nat.cast_le.mpr (a i).listed_shared.le).trans (m i)))

theorem pay_pairs : Paid F (fun i => (q i,a i))
    (fun i => (a i).pureData (fun j => c (q i,j))) T := by
  let Y := (X × Board) × Ids
  have v := Fixed.var (F:=F) (X:=Y)
  have u := Fixed.var (F:=F) (X:=Y × ℕ)
  have j := u.fst.snd.snd.get (u.snd.quot (.num 2))
  have o := (u.fst.fst.snd.fst.snd.get j).fst
  have l := ((u.snd.rem (.num 2)).eq (.num 1)).by_test o j
  have ob := (u.fst.fst.fst.pair l).seq r
  have z : Paid F (fun i => (q i,a i)) (fun i => ((q i,a i),(a i).pure)) T :=
    Paid.input.pair (Paid.input.snd.seq (pay_pure a b m))
  have w : Budget (fun i => 2*T i) := fun i => by linarith [b i]
  refine z.seq (((Fixed.num 2).times v.snd.fst).payTab (.num 0)
    ob _ w ?_ |>.grow 2 (fun i => by simp))
  intro i
  have d := (Nat.cast_le.mpr (a i).listed_pure.le).trans (m i)
  change ((2 * (a i).pure.1 : ℕ) : ℝ) ≤ 2*T i
  push_cast; linarith

end

end NR53.Packing

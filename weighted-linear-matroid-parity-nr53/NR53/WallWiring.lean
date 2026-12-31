import NR53.WallNarrow
import NR53.WallCombineFee
import UMP.WallStreamComplete
import NR53.WallReplyPaid
import NR53.SeparatePaid
import UMP.WallWidthVolume

/-! A live side is certified by a nonzero coordinate. Equal addresses that cancel do not produce false positives. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary

section
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a
variable {H C D : Static.Wall n r N} {i j l : ℕ}
    {p q : Node n r N × Node n r N} {stock : Depot F}
local notation "δ₀" => UMP.Frozen.Chart.positivePart (Config.frozen (Reverse.setup s Z N) t a)
local notation "δ₁" => keptPairs s Z t a
local notation "sub₀" => cuts s Z t a
local notation "tr₀" => ds.map Step2.pivot
open UMP.Shell.Border

def probe (z : Sparse F) : Mixture F := ((1,z),0,z)
def activeSide (z : Sparse F) (b : Bool) : Bool :=
  let test := fun x : Address => (!(x.1 ^^ b)) && !decide ((probe z).spot x = 0)
  test z.1.1 || test z.2.1

variable {z : Sparse F} {v : Node n r N ⊕ Node n r N → F}

omit [DecidableEq F] in
theorem Codes.asProbe (h : Codes s Z t a z v) : Mixture.Represents s Z t a (probe z) v := by
  simpa [probe] using (Mixture.represents (b := probe z) h h)

theorem Codes.active (h : Codes s Z t a z v) (b : Bool) :
    activeSide z b = true ↔ ∃ i, v i ≠ 0 ∧ Cuts.side i = b := by
  have side (i : (Λ)) : Cuts.side i = (coord HI.ident i).1 := by cases i <;> rfl
  have e (x : Address) : (!(x.1 ^^ b) && !decide ((Wall.probe z).spot x = 0)) = true ↔
      x.1 = b ∧ (Wall.probe z).spot x ≠ 0 := by
    cases x with
    | mk u i => cases b <;> cases u <;> simp
  have get (x : Address) (m : x.1 = b ∧ (Wall.probe z).spot x ≠ 0) :
      ∃ i, v i ≠ 0 ∧ Cuts.side i = b := by
    obtain ⟨i,n,u⟩ := h.asProbe.exists_nz m.2
    exact ⟨i,n,by rw [side,u,m.1]⟩
  simp only [activeSide,Bool.or_eq_true,e]
  constructor
  · exact fun u => u.elim (get _) (get _)
  · rintro ⟨i,hv,hi⟩
    have hz : (Wall.probe z).spot (coord HI.ident i) ≠ 0 := by rw [h.asProbe.coordinate];exact hv
    have m := Mixture.mem hz
    simp [Mixture.options,Wall.probe] at m
    rw [side] at hi
    grind

theorem fixed_activeSide {a : X → Sparse F} (h : Fixed F a) (b : Bool) :
    Fixed F (fun i => activeSide (a i) b) := by
  have p : Fixed F (fun i => probe (a i)) :=
    ((Fixed.lit 1).pair h).pair ((Fixed.lit 0).pair h)
  exact ((h.fst.fst.fst.xor (.bit b)).neg.both
    (Mixture.fixed_spot p h.fst.fst).isZero.neg).either
      ((h.snd.fst.fst.xor (.bit b)).neg.both (Mixture.fixed_spot p h.snd.fst).isZero.neg)

end

/-! Materialized rows carry a child flag, an inherited-tip flag and a pair of local indices. The arithmetic used for a shared entrance is ordinary two-dimensional array indexing. -/
section
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join
open NR53.Shell (addr)
open UMP.Shell.Border

section

abbrev Router (F : Type) :=
  ((ℕ × ℕ) × ℕ × ℕ × ℕ) × Atlas F × Terminal.Map × Mem (Bool × Bool) × Mem (Sparse F) × Mem ℕ

def location (m x : ℕ) := if x < m then x else x-m
def stem (n j k : ℕ) := 4*(j*(n+2)+k)
def numberAt (a : Router F) (x : ℕ) :=
  let m := a.1.1.1
  let z := a.2.2.1 x
  if x < m then stem a.1.1.2 z.1 z.2.1 else
  if x < 2*m then 4*(x-m)+1 else if x = 2*m then 2 else 3
def ownerAt (a : Router F) (x : ℕ) := (a.2.2.1 (location a.1.1.1 x)).1
def nextAt (a : Router F) (x : ℕ) :=
  let z := a.2.2.1 (location a.1.1.1 x)
  stem a.1.1.2 z.1 (z.2.1+1)

theorem stem_inj {n a b : ℕ} (p : i < n+2) (q : j < n+2)
    (e : stem n a i = stem n b j) : a = b ∧ i = j := by
  have h : a*(n+2)+i = b*(n+2)+j := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) e
  rcases lt_trichotomy a b with l|l|l
  · have u := Nat.mul_le_mul_right (n+2) l
    rw [Nat.succ_mul] at u
    omega
  · subst b;exact ⟨rfl,by omega⟩
  · have u := Nat.mul_le_mul_right (n+2) l
    rw [Nat.succ_mul] at u
    omega

namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val

def flags (p : d.R) : Bool × Bool :=
  match p.owner with
  | .inl _ => (false,false)
  | .inr C => (true,decide (lookupTip d.s d.Z d.t d.a d.H ∈ C))

structure Wiring where
  t : d.Tickets
  distinct : d.rows.Nodup
  bits : Mem (Bool × Bool)
  V : Mem (Sparse F)
  levels : Mem ℕ
  marked : ∀ i : Fin d.m, bits i.val = d.flags (d.rows.get i)
  coordinate : ∀ x, Codes d.s d.Z d.t d.a (V (addr x)) (d.unmasked x)
  graded : ∀ x, levels (addr x) = d.slots x

namespace Wiring
variable {d} (w : d.Wiring)
def raw : Router F := (((d.m,d.n),d.h,d.p,d.b),d.w,w.t.items,w.bits,w.V,w.levels)
def key (i : d.V) := numberAt w.raw (addr i)
def id (i : Fin d.m) := w.t.key (d.rows.get i).owner
abbrev start (d : Task F) := Probe.anchor (Fin d.m)
abbrev stop (d : Task F) := Probe.test (Fin d.m)

theorem member (i : Fin d.m) : d.rows.get i ∈ d.canonical := d.inside _ (d.rows.get_mem i)

theorem bound (i : Fin d.m) : (d.rows.get i).index < d.n+2 := by
  rcases (mem_table d.c d.cut).mp (member i) with ⟨e,_,h⟩|⟨C,_,k,a,m,h⟩
  · rw [← h];change 1 < d.n+2;omega
  · have b := (mem_ladder.mp m).2.1.trans (last_le C (d.prev C))
    have q : Static.capacity C ≤ d.n := by
      simpa [Static.capacity] using card_le_univ (localSupport univ C)
    rw [← h];change k < d.n+2;omega

theorem enter (i : Fin d.m) :
    w.key (.inl i) = stem d.n (w.id i) (d.rows.get i).index := by
  simp [key,numberAt,raw,addr,i.isLt,w.t.first,w.t.second,id]

theorem exit (i : Fin d.m) : w.key (.inr (.inl i)) = 4*i.val+1 := by
  simp [key,numberAt,raw,addr,show d.m+i.val < 2*d.m by omega]

theorem root : w.key (start d) = 2 := by
  simp [key,numberAt,raw,addr,start,Probe.anchor,show ¬2*d.m < d.m by omega]

theorem tail : w.key (stop d) = 3 := by
  simp [key,numberAt,raw,addr,stop,Probe.test,show ¬2*d.m+1 < d.m by omega]

theorem owner_eq {i j : Fin d.m} (h : w.id i = w.id j) :
    (d.rows.get i).owner = (d.rows.get j).owner :=
  w.t.inj _ (d.rows.get_mem i) _ (d.rows.get_mem j) h

theorem enter_eq {i j : Fin d.m} (h : w.key (.inl i) = w.key (.inl j)) :
    (d.rows.get i).owner = (d.rows.get j).owner ∧
      (d.rows.get i).index = (d.rows.get j).index := by
  rw [w.enter,w.enter] at h
  have e := stem_inj (bound i) (bound j) h
  exact ⟨w.owner_eq e.1,e.2⟩

end Wiring

end Task

end

/-! Only entrances of the same owner and stage can share a storage location. A single physical matrix entry therefore serves all copies. -/
namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val
namespace Wiring
variable {d} (w : d.Wiring)
local notation "λ₀" => lookupTip d.s d.Z d.t d.a d.H

theorem enter_value (i : Fin d.m) :
    (d.rows.get i).enter =
      match (d.rows.get i).owner with
      | .inl e => Records.atom d.s d.Z d.t d.a e false
      | .inr C => entrance d.s d.Z d.t d.a d.H C (d.rows.get i).index := by
  rcases (mem_table d.c d.cut).mp (member i) with ⟨e,_,h⟩|⟨C,_,k,a,m,h⟩ <;> rw [← h] <;> rfl

theorem equal {x y : d.V} (e : w.key x = w.key y) : d.rawKey x = d.rawKey y := by
  rcases x with i|i|(_|_) <;> rcases y with j|j|(_|_)
  · obtain ⟨f,u⟩ := w.enter_eq e
    change some (d.rows.get i).enter = some (d.rows.get j).enter
    rw [enter_value i,enter_value j,f,u]
  all_goals
    try rfl
  all_goals
    simp only [w.enter,w.exit,show w.key (.inr (.inr false)) = 2 from w.root,
      show w.key (.inr (.inr true)) = 3 from w.tail,stem] at e
    first | omega | (have he : i = j := Fin.ext (by omega);rw [he])

theorem shared {x y : d.V} (e : w.key x = w.key y) (z : d.V) :
    d.M x z = d.M y z ∧ d.M z x = d.M z y := by
  let a := d.canonical
  have h (i : Fin d.m) : ∃ j : Fin a.length, a.get j = d.rows.get i :=
    List.mem_iff_get.mp (member i)
  choose f hf using h
  let q := UMP.Shell.Chain.choose f (@_root_.id Bool)
  have eq (u : d.V) : foldKey d.s d.Z d.t d.a d.H d.prev (q u) = d.rawKey u := by
    rcases u with i|i|(_|_)
    · change some (a.get (f i)).enter = some (d.rows.get i).enter
      rw [hf]
    · change some (a.get (f i)).exit = some (d.rows.get i).exit
      rw [hf]
    · rfl
    · rfl
  have map (u v : d.V) :
      ordinaryTable d.s d.Z d.t d.a d.H d.P a (q u) (q v) = d.M u v := by
    unfold M
    rw [ordinaryTable_eq _ _ _ _ _ _ _ 0,ordinaryTable_eq _ _ _ _ _ _ _ 0]
    exact congrFun (congrFun (restrict_test d.s d.Z d.t d.a d.H d.P 0 0 f hf) u) v
  have h := foldKey_same d.basis d.good d.bound d.hit d.cut d.valid (q x) (q y)
    ((eq x).trans ((w.equal e).trans (eq y).symm)) (q z)
  exact ⟨(map x z).symm.trans (h.1.trans (map y z)),(map z x).symm.trans (h.2.trans (map z y))⟩

def endAt (d : Task F) (i : Fin d.m) (b : Bool) : d.V :=
  if b then .inr (.inl i) else .inl i
theorem loc (i : Fin d.m) (b : Bool) :
    location d.m (addr (endAt d i b)) = i.val := by
  cases b <;> simp [endAt,addr,location,i.isLt]

theorem tag (i : Fin d.m) (b : Bool) : ownerAt w.raw (addr (endAt d i b)) = w.id i := by
  change (w.t.items (location d.m _)).1 = _
  rw [loc,w.t.first];rfl

theorem same_id {i j : Fin d.m} {b c : Bool}
    (e : w.key (endAt d i b) = w.key (endAt d j c)) : w.id i = w.id j := by
  cases b <;> cases c <;> simp only [endAt,Bool.false_eq_true,ite_false,ite_true,
    w.enter,w.exit] at e
  · exact (stem_inj (bound i) (bound j) e).1
  · unfold stem at e;omega
  · unfold stem at e;omega
  · rw [show i = j from Fin.ext (by omega)]

end Wiring
end Task

/-! Scalar access to one alternating entry. Forced edges join consecutive records. The distinguished test position stays zero. -/
namespace Router
variable (a : Router F) {i j : ℕ}

def m := a.1.1.1
def pos (i : ℕ) := location (m a) i
def level (i : ℕ) := (a.2.2.1 (pos a i)).2.1-1
def bit (i : ℕ) := a.2.2.2.1 (pos a i)
def vec (i : ℕ) := a.2.2.2.2.1 i
def enter (i : ℕ) := decide (i < m a)
def exit (i : ℕ) := !enter a i && decide (i < 2*m a)
def anchor (i : ℕ) := decide (i = 2*m a)
def test (i : ℕ) := decide (i = 2*m a+1)
def extra (i : ℕ) := enter a i && !decide (level a i = 0)
def follow (i j : ℕ) := enter a i && exit a j &&
    decide (ownerAt a j = ownerAt a i) && decide (level a j + 1 = level a i)
def pin (i : ℕ) := enter a i && (bit a i).2
def hidden (i : ℕ) := exit a i && (bit a i).2
def deny (i j : ℕ) :=
  (exit a i && exit a j && (bit a i).1 && decide (ownerAt a i = ownerAt a j)) ||
  (hidden a i && anchor a j) || (anchor a i && hidden a j)
def contact (i j : ℕ) := sample (vec a i) fun u =>
  sample (vec a j) (skew a.2.1 u)
def signal (i j : ℕ) :=
  if test a i || test a j then 0
  else if extra a i then (if follow a i j then 1 else 0)
  else if extra a j then (if follow a j i then -1 else 0)
  else if pin a i then (if anchor a j then 1 else 0)
  else if pin a j then (if anchor a i then -1 else 0)
  else if deny a i j then 0 else contact a i j

end Router

end

end NR53.Ladder.Wall

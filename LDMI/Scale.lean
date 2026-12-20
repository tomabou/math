import LDMI.Control
import LDMI.Sweep

/-! A scale is a positive upper bound for each index range. A program
certificate carries one constant valid for every input. For degree d
the work is bounded by c·s^d and the space by c·s^min(d,3).
Constants are checked inequalities on *the syntax produced*. -/
namespace LDMI
variable {K W V I : Type}

theorem Axis.nodup (d : Axis I) : d.indices.Nodup := by
  induction d with
  | fin n _ => exact List.nodup_finRange _
  | sum a b u v =>
    apply (u.map Sum.inl_injective).append (v.map Sum.inr_injective)
    intro x l r
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp l
    simp at r

theorem Axis.complete [DecidableEq I] [Fintype I] (d : Axis I) :
    d.indices.toFinset = Finset.univ := by ext; simp [d.contains]

theorem Axis.length_eq [Fintype I] (d : Axis I) : d.len = Fintype.card I := by
  classical
  rw [len,← List.toFinset_card_of_nodup d.nodup,d.complete,Finset.card_univ]

structure Scale (K W : Type) where
  dims : Dimensions

def Scale.size (m : Scale K W) := m.dims.limit

theorem Scale.startup (m : Scale K W) : 11 ≤ m.size := by
  simp only [Scale.size,Dimensions.limit,inputSize]
  omega

theorem Scale.pos (m : Scale K W) : 0 < m.size := lt_of_lt_of_le (by decide) m.startup

structure Range (m : Scale K W) (V : Type) where
  axis : Axis V
  extent : Extent m.dims axis.len
  formed : axis.fits m.dims

namespace Range
variable {m : Scale K W}
def sweep (v : Range m V) : Sweep V := ⟨v.axis.indices,v.axis.contains⟩
def limit (v : Range m V) : LoopBound v.axis := ⟨m.dims,v.extent,v.formed⟩
theorem small (v : Range m V) : v.axis.len ≤ m.size := v.extent.le
def card [Fintype V] (v : Range m V) : Extent m.dims (Fintype.card V) :=
  ⟨v.extent.expr,v.extent.exactSize.trans v.axis.length_eq⟩
def fin (m : Scale K W) (n : ℕ) (e : Extent m.dims n) : Range m (Fin n) :=
  ⟨.fin n e.expr,⟨e.expr,by simpa only [Axis.length_eq,Fintype.card_fin] using e.exactSize⟩,e.exactSize⟩
end Range

namespace Scale
def cap (m : Scale K W) (d c : ℕ) := c * m.size ^ d

variable (m : Scale K W) {d e a b i j x y k : ℕ}

theorem const (d c : ℕ) : c ≤ m.cap d c := Nat.le_mul_of_pos_right _ (Nat.pow_pos m.pos)

theorem mono (h : d ≤ e) (g : i ≤ j) : m.cap d i ≤ m.cap e j :=
  Nat.mul_le_mul g (Nat.pow_le_pow_right m.pos h)

/-- Three dimension reads, three products by small constants,
three additions, loop start and the final test. -/
theorem setup {a : ℕ} (h : 1 ≤ a) : 11 ≤ m.cap a 2 := by
  apply le_trans m.startup
  simpa only [cap,Nat.pow_one,Nat.one_mul] using m.mono (i := 1) (j := 2) h (by decide)

theorem pay (p : x ≤ m.cap a i) (q : y ≤ m.cap b j) (u : a ≤ d) (v : b ≤ d) (k : ℕ) :
    x + y + k ≤ m.cap d (i + j + k) := by
  have l := p.trans (m.mono u le_rfl)
  have r := q.trans (m.mono v le_rfl)
  simpa only [cap,Nat.add_mul] using Nat.add_le_add (Nat.add_le_add l r) (m.const d k)

theorem choose {c t z : ℕ} (p : x ≤ m.cap a i) (q : y ≤ m.cap b j)
    (r : z ≤ m.cap c t) (u : a ≤ d) (v : b ≤ d) (w : c ≤ d) (k : ℕ) :
    x + k + max y z ≤ m.cap d (i + j + t + k) := by
  have l := m.pay p q u v k
  have h := m.pay p r u w k
  apply le_trans _ (m.mono (le_refl d) (show i + (j + t) + k ≤ i + j + t + k by omega))
  have l' := l.trans (m.mono (le_refl d) (show i+j+k ≤ i+(j+t)+k by omega))
  have r' := h.trans (m.mono (le_refl d) (show i+t+k ≤ i+(j+t)+k by omega))
  omega

theorem repeat_bound (p : x ≤ m.cap a i) (u : y ≤ m.size) (j : ℕ) :
    y * (x + j) ≤ m.cap (a+1) (i+j) := by
  have le := Nat.add_le_add p (m.const a j)
  have t := Nat.mul_le_mul u le
  simpa only [cap,Nat.pow_succ,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,
    Nat.mul_comm] using t

end Scale

structure SpaceOf (m : Scale K W) (A : Type) (d c : ℕ) where
  layout : Layout K W A
  ok : layout.words ≤ m.cap d c

namespace SpaceOf
variable {m : Scale K W} {A B : Type} {d e i j : ℕ}
def bit (m : Scale K W) : SpaceOf m Bool 0 1 := ⟨.bit,by simp [Layout.words,Scale.cap]⟩
def index (m : Scale K W) : SpaceOf m Nat 0 1 := ⟨.index,by simp [Layout.words,Scale.cap]⟩
def field (m : Scale K W) : SpaceOf m K 0 1 := ⟨.field,by simp [Layout.words,Scale.cap]⟩
def weight (m : Scale K W) : SpaceOf m W 0 1 := ⟨.weight,by simp [Layout.words,Scale.cap]⟩
def idx (v : Range m V) : SpaceOf m V 0 1 := ⟨.idx v.axis,by simp [Layout.words,Scale.cap]⟩
def mask (v : Range m V) : SpaceOf m (Finset V) 1 2 :=
  ⟨.mask v.axis,by simp only [Layout.words,Scale.cap,Nat.pow_one]; have := v.small; have := m.pos; omega⟩
def pair (p : SpaceOf m A d i) (q : SpaceOf m B e j) :
    SpaceOf m (A × B) (max d e) (i+j+2) :=
  ⟨.pair p.layout q.layout,by
    have := m.pay p.ok q.ok (le_max_left ..) (le_max_right ..) 2
    rw [Layout.words]; omega⟩
def sum (p : SpaceOf m A d i) (q : SpaceOf m B e j) :
    SpaceOf m (A ⊕ B) (max d e) (i+j+2) :=
  ⟨.sum p.layout q.layout,by
    have := m.pay p.ok q.ok (le_max_left ..) (le_max_right ..) 2
    rw [Layout.words]; omega⟩
def opt (p : SpaceOf m A d i) : SpaceOf m (Option A) d (i+2) :=
  ⟨.opt p.layout,by
    simpa only [Layout.words,Scale.cap,Nat.add_mul,Nat.add_comm] using Nat.add_le_add p.ok (m.const d 2)⟩
def arr (p : SpaceOf m A d i) (v : Range m V) : SpaceOf m (V → A) (d+1) (i+1+1) :=
  ⟨.arr v.axis p.layout,by
    have h := Nat.add_le_add (m.const (d+1) 1) (m.repeat_bound p.ok v.small 1)
    rw [Layout.words,Nat.add_comm 1 p.layout.words]
    simpa only [Scale.cap,Nat.add_mul,Nat.add_comm] using h⟩
def pack (p : SpaceOf m A d i) (t : Tag A B) : SpaceOf m B d i := ⟨.record t p.layout,p.ok⟩
end SpaceOf

def arithmetic (K W : Type) [Field K] [DecidableEq K] [Field W] [LinearOrder W] : Ops K W :=
  ⟨0,1,(·+·),(·-·),(·*·),fun x => decide (x = 0),Inv.inv,
   0,(·+·),(·-·),(·/2),fun x y => decide (x ≤ y)⟩

structure Prog (m : Scale K W) [Field K] [DecidableEq K] [Field W] [LinearOrder W]
    {Γ A : Type} (d c : ℕ) (f : Γ → A) where
  code : Code (arithmetic K W) f
  work : code.bound ≤ m.cap d c
  memory : code.space ≤ m.cap (min 3 d) c
  nodes : code.nodes ≤ c
  short : code.short m.dims m.size
  form : Control
  control_eq : code.control = form

end LDMI

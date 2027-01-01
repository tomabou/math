import WLMI.WeightBits.Bridge
import WLMI.Language.SetupRun

/-!
# Heights of the raw compiler values

The peak is a natural magnitude, before taking logarithms. In particular,
the size of a handle is measured by all the integer parameters in the
object that it references. Nothing below charges traversal of that object
to the compiler.
-/

namespace WLMI.WeightBits
open Twin Setup

def opPeak : Instruction → ℕ
  | .read n | .colors n | .entries n | .len n | .feq n | .fle n | .val n | .inside n => n
  | .index m n | .front m n | .back m n | .separate m n | .combine m n | .quotient m n
  | .rem m n => max m n
  | _ => 0

def treePeak : Twin.Tree → ℕ
  | .atom a => opPeak a
  | .seq p q | .pair p q => max (treePeak p) (treePeak q)
  | .branch t p q | .option t p q | .sum t p q | .unwind t p q =>
      max (treePeak t) (max (treePeak p) (treePeak q))
  | .table n p | .alarm n p => max n (treePeak p)
  | .stream n p q | .fold n p q | .repeatUntil n p q =>
      max n (max (treePeak p) (treePeak q))

def drawPeak : Draw → ℕ
  | .empty | .fair => 0
  | .array n d => max n (drawPeak d)
  | .pair d e => max (drawPeak d) (drawPeak e)

def Within (k : ℕ) (tree : Twin.Tree) : Prop := treePeak tree ≤ 2^k

theorem atom_static {k : ℕ} {a : Instruction} (h : Within k (.atom a)) :
    Static k a := by
  cases a <;> simp only [Within,treePeak,opPeak,Static,max_le_iff] at h ⊢ <;> tauto

namespace SetupBits

variable {X Y Z : SortTag} {k b c n t v w : ℕ}

/-- The peak includes the parameters of all previously constructed objects. -/
def valuePeak : (X : SortTag) → X.El → ℕ
  | .num, n => n
  | .bit, _ => 0
  | .tree, t => treePeak t
  | .draw, d => drawPeak d
  | .pair a b, x => max (valuePeak a x.1) (valuePeak b x.2)

/-- Charged constants are syntax literals. The only data-dependent charge
is the smaller operand of a multiplication. -/
def charge : {X Y : SortTag} → Prim X Y → X.El → ℕ
  | _,_,.num n,_ => n
  | _,_,.leaf a,_ => opPeak a
  | _,_,.mul,x => min x.1 x.2
  | _,_,_,_ => 0

structure Tick where
  small : ℕ
  peak : ℕ

def atomTick (p : Prim X Y) (x : X.El) : Tick :=
  ⟨charge p x, max (valuePeak X x) (valuePeak Y (p.eval x))⟩

def Allowed (k : ℕ) (l : List Tick) : Prop := ∀ a ∈ l, a.small ≤ 2^k

def grow (k b t : ℕ) := b + t*(k+2)

theorem grow_ge (k b t : ℕ) : b ≤ grow k b t := Nat.le_add_right ..

theorem grow_mono (k b : ℕ) {m n : ℕ} (h : m ≤ n) :
    grow k b m ≤ grow k b n := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem grow_add (k b m n : ℕ) : grow k b (m+n) = grow k (grow k b m) n := by
  unfold grow
  rw [Nat.add_mul,Nat.add_assoc]

structure Out (k b : ℕ) (l : List Tick) (v t : ℕ) : Prop where
  length : l.length ≤ t
  value : v ≤ 2^(grow k b t)
  records : ∀ a ∈ l, a.peak ≤ 2^(grow k b t)

variable {l l' : List Tick} {m : ℕ}

theorem Allowed.append : Allowed k (l++l') ↔ Allowed k l ∧ Allowed k l' := by
  simp only [Allowed,List.mem_append]
  constructor
  · exact fun h => ⟨fun a ha => h a (.inl ha),fun a ha => h a (.inr ha)⟩
  · exact fun h a ha => ha.elim (h.1 a) (h.2 a)

theorem Out.join (p : Out k b l v t) (q : Out k (grow k b t) l' w n) :
    Out k b (l++l') (max v w) (t+n) := by
  have hh : 2^(grow k b t) ≤ 2^(grow k b t + n*(k+2)) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  constructor
  · rw [List.length_append]; exact Nat.add_le_add p.length q.length
  · rw [grow_add]; exact max_le (p.value.trans hh) q.value
  · rw [grow_add]
    intro a ha
    rcases List.mem_append.mp ha with hp|hq
    · exact (p.records _ hp).trans hh
    · exact q.records _ hq

theorem Out.weaken (p : Out k b l v t) (hv : w ≤ v) (ht : t ≤ n) :
    Out k b l w n := by
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (grow_mono k b ht)
  exact ⟨p.length.trans ht,(hv.trans p.value).trans h,fun a ha => (p.records a ha).trans h⟩

theorem Out.same (p : Out k b l v t) (ht : t ≤ n) : Out k b l v n :=
  p.weaken le_rfl ht

theorem bounded_atom (p : Prim X Y) (x : X.El) (hx : valuePeak X x ≤ 2^b)
    (hs : charge p x ≤ 2^k) : valuePeak Y (p.eval x) ≤ 2^(b+(k+2)) := by
  have hx' := hx.trans (Nat.pow_le_pow_right (n:=2) (by decide)
    (show b ≤ b+(k+2) by omega))
  have hs' := hs.trans (Nat.pow_le_pow_right (n:=2) (by decide)
    (show k ≤ b+(k+2) by omega))
  cases p <;> simp only [valuePeak,Prim.eval,charge,treePeak,drawPeak,max_le_iff] at hx hx' hs hs' ⊢
  case unary p =>
    cases p <;> simp only [Unary.make,opPeak] <;> exact hx'
  case binary p =>
    cases p <;> simp only [Binary.make,opPeak,max_le_iff] <;> exact hx'
  case mul =>
    have h : x.1*x.2 ≤ 2^b * 2^k := by
      rcases min_le_iff.mp hs with h|h
      · rw [Nat.mul_comm]; exact Nat.mul_le_mul hx.2 h
      · exact Nat.mul_le_mul hx.1 h
    rw [← Nat.pow_add] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  case add =>
    have h : x.1+x.2 ≤ 2^(b+1) := by rw [Nat.pow_succ,Nat.mul_two]; exact Nat.add_le_add hx.1 hx.2
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  case sub => exact (Nat.sub_le ..).trans hx'.1
  case div => exact (Nat.div_le_self ..).trans hx'.1
  case mod => exact (Nat.mod_le ..).trans hx'.1
  all_goals first | exact hx' | exact hx'.1 | exact hx'.2 | exact hs'

theorem out_atom (p : Prim X Y) (x : X.El) (hx : valuePeak X x ≤ 2^b)
    (hs : Allowed k [atomTick p x]) :
    Out k b [atomTick p x] (valuePeak Y (p.eval x)) (Gen.ticks p) := by
  have ho := bounded_atom p x hx (k:=k) (hs _ (List.mem_cons_self ..))
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (grow_mono k b (show 1 ≤ Gen.ticks p from Gen.ticks_pos p))
  simp only [grow,one_mul] at h
  refine ⟨Gen.ticks_pos p,ho.trans h,?_⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact max_le (hx.trans (Nat.pow_le_pow_right (by decide) (grow_ge ..))) (ho.trans h)

end SetupBits
end WLMI.WeightBits

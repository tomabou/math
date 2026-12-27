import WLMI.History.Coverage
import WLMI.WeightBits.Policy

/-!
# The field part of a rational journal

A single positive denominator covers the entire field history. Only
multiplication and inversion require a local estimate. The multiplier
need only be small on one side. Zero inversion is totalized as usual.
-/
noncomputable section
namespace WLMI.History
open Twin WeightBits
variable {d b k r n : ℕ} {x y : V}

inductive FieldAt (d b : ℕ) : V → Prop
  | unit : FieldAt d b .unit
  | nat {a} : FieldAt d b (.nat a)
  | int {a} : FieldAt d b (.int a)
  | real {a} : FieldAt d b (.real a)
  | bit {a} : FieldAt d b (.bit a)
  | field {a} (h : AtDen d b a) : FieldAt d b (.field a)
  | prod {x y : V} (hx : FieldAt d b x) (hy : FieldAt d b y) : FieldAt d b (.prod x y)
  | empty : FieldAt d b .empty
  | full {x : V} (hx : FieldAt d b x) : FieldAt d b (.full x)
  | left {x : V} (hx : FieldAt d b x) : FieldAt d b (.left x)
  | right {x : V} (hx : FieldAt d b x) : FieldAt d b (.right x)
  | stack {xs : List V} (h : ∀ x ∈ xs, FieldAt d b x) : FieldAt d b (.stack xs)
  | array {n : ℕ} {f : Fin n → V} (h : ∀ i, FieldAt d b (f i)) : FieldAt d b (.array f)

namespace FieldAt

theorem change {e c : ℕ} (hx : FieldAt d b x) (he : ∀ {a}, AtDen d b a → AtDen e c a) :
    FieldAt e c x := by
  induction hx with
  | unit => exact .unit
  | nat => exact .nat
  | int => exact .int
  | real => exact .real
  | bit => exact .bit
  | field h => exact .field (he h)
  | prod _ _ hx hy => exact .prod hx hy
  | empty => exact .empty
  | full _ hx => exact .full hx
  | left _ hx => exact .left hx
  | right _ hx => exact .right hx
  | stack _ ih => exact .stack ih
  | array _ ih => exact .array ih

theorem scalar (h : FieldAt d b x) : AtDen d b x.scalar := by
  cases h <;> simp only [Value.scalar] <;> first | exact AtDen.zero .. | assumption

theorem fst (h : FieldAt d b x) : FieldAt d b x.fst := by
  cases h <;> simp only [Value.fst] <;> first | exact .unit | assumption

theorem snd (h : FieldAt d b x) : FieldAt d b x.snd := by
  cases h <;> simp only [Value.snd] <;> first | exact .unit | assumption

theorem items (h : FieldAt d b x) : ∀ v ∈ x.items, FieldAt d b v := by
  cases h <;> simp_all [Value.items]

theorem read (h : FieldAt d b x) (i : ℕ) : FieldAt d b (x.read i) := by
  cases h <;> simp only [Value.read] <;> try exact .unit
  split
  · apply_assumption
  · exact .unit

theorem pop {xs : List V} (h : ∀ v ∈ xs, FieldAt d b v) :
    FieldAt d b (Value.pop xs) := by
  cases xs with
  | nil => exact .empty
  | cons a as =>
    exact .full (.prod (h a (List.mem_cons_self ..)) (.stack
      (fun y hy => h y (List.mem_cons_of_mem _ hy))))

theorem maybe (h : FieldAt d b x) (he : x.maybe = some y) : FieldAt d b y := by
  cases h <;> simp_all [Value.maybe]

theorem out_left (h : FieldAt d b x) (he : x.out = .inl y) : FieldAt d b y := by
  cases h <;> simp_all [Value.out] <;> subst y <;> exact .unit

theorem out_right (h : FieldAt d b x) (he : x.out = .inr y) : FieldAt d b y := by
  cases h <;> simp_all [Value.out]

end FieldAt

def Local (k : ℕ) (a : Instruction) (x : V) : Prop :=
  match a with
  | .kmul => WeightBits.Height x.fst.scalar k ∨ WeightBits.Height x.snd.scalar k
  | .kinv => WeightBits.Height x.scalar k
  | _ => True

theorem field_step {op : Instruction} (hb : d ≤ 2^b) (hx : FieldAt d b x) (hs : Local k op x) :
    ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧ FieldAt (d*e) (b+(k+2)) (op.apply x) := by
  have same : ∀ y, FieldAt d b y →
      ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧ FieldAt (d*e) (b+(k+2)) y := by
    intro y h
    refine ⟨1, by decide, Nat.two_pow_pos _, ?_⟩
    rw [Nat.mul_one]
    exact h.change fun ha => ha.mono (Nat.le_add_right ..)
  have plus : ∀ a, AtDen d (b+1) a →
      ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧ FieldAt (d*e) (b+(k+2)) (.field a) := by
    intro a h
    refine ⟨1, by decide, Nat.two_pow_pos _, ?_⟩
    rw [Nat.mul_one]
    exact .field (h.mono (by omega))
  have times : ∀ a c, AtDen d b a → WeightBits.Height c k →
      ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧ FieldAt (d*e) (b+(k+2)) (.field (a*c)) :=
    fun a c ha hc => ⟨c.den,Nat.pos_of_ne_zero c.den_nz,hc.2,
      .field ((ha.mul hc.atDen).mono (by omega))⟩
  cases op <;> simp only [Instruction.apply, Local] at hs ⊢
  case copy | colors | entries | val | front | pack | unpack => exact same _ hx
  case fst => exact same _ hx.fst
  case snd => exact same _ hx.snd
  case nil => exact same _ .empty
  case some => exact same _ (.full hx)
  case left => exact same _ (.left hx)
  case right => exact same _ (.right hx)
  case emptyList => exact same _ (.stack (by simp))
  case push =>
    apply same
    apply FieldAt.stack
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hx.fst
    · exact hx.snd.items _ hv
  case pop => exact same _ (.pop hx.items)
  case read => exact same _ (hx.fst.read _)
  case inside =>
    split
    · exact same _ (.full hx)
    · exact same _ .empty
  case separate =>
    split
    · exact same _ (.left hx)
    · exact same _ (.right .nat)
  case kzero => exact same _ (.field (AtDen.zero ..))
  case kone => exact same _ (.field (AtDen.one hb))
  case kadd => exact plus _ (hx.fst.scalar.add hx.snd.scalar)
  case ksub => exact plus _ (hx.fst.scalar.sub hx.snd.scalar)
  case kmul =>
    rcases hs with h|h
    · rw [mul_comm]; exact times _ _ hx.snd.scalar h
    · exact times _ _ hx.fst.scalar h
  case kinv =>
    have h := times _ _ (AtDen.one hb) hs.inv
    rw [one_mul] at h
    exact h
  all_goals apply same; constructor

def fields (k : ℕ) : Policy (WeightBits.State k) where
  Good s := FieldAt s.den s.bound
  Ext := WeightBits.Ext
  Static n := n ≤ 2^k
  Safe := Local k
  refl := Ext.refl
  trans := Ext.trans
  more := Ext.more
  mono := by
    intro s t n x h hx
    obtain ⟨e,j,hd,he,hb⟩ := h.rescale
    rw [hd,hb]
    exact hx.change fun ha => ha.scale he
  nat := fun _ _ => .nat
  prod := FieldAt.prod
  fst := FieldAt.fst
  snd := FieldAt.snd
  inl := FieldAt.out_left
  inr := FieldAt.out_right
  some := FieldAt.maybe
  empty := .empty
  full := FieldAt.full
  items := FieldAt.items
  stack := FieldAt.stack
  array := FieldAt.array
  step := by
    intro s op x hx hs
    obtain ⟨e,he,hk,hy⟩ := field_step s.small hx hs
    have hle : e ≤ 2^(k+2) := hk.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hd : s.den * e ≤ 2^(s.bound+(k+2)) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul s.small hle
    let t : WeightBits.State k := ⟨s.den*e,s.bound+(k+2),Nat.mul_pos s.pos he,hd,by omega⟩
    exact ⟨t,⟨by simp [t],e,k+2,rfl,hle,rfl⟩,hy⟩

end WLMI.History

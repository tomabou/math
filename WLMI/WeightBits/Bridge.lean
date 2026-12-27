import WLMI.WeightBits.Covered
import WLMI.Language.Instructions

/-!
# Guarded execution of a WLMI interpreter atom

All cases use the original, type-erased instruction set, including its
totalized behavior on ill-formed inputs. Three operand guards isolate
the side conditions on multiplication and inversion.
-/

namespace WLMI.WeightBits
open Twin

variable {K : Type u} {d b c k : ℕ} {x y : Value K} {op : Instruction}

def Static (k : ℕ) : Instruction → Prop
  | .len n | .back n _ | .combine _ n | .index _ n => n ≤ 2^k
  | _ => True

def Guard (k : ℕ) (op : Instruction) (x : Value K) : Prop :=
  match op with
  | .rtimes => RealHeight x.fst.weight k ∨ RealHeight x.snd.weight k
  | .rinv => RealHeight x.weight k
  | .nmul => x.fst.natural ≤ 2^k ∨ x.snd.natural ≤ 2^k
  | _ => True

def Safe (k : ℕ) (op : Instruction) (x : Value K) : Prop :=
  Static k op ∧ Guard k op x

/-- A purely syntactic sufficient condition on the two nonfield sorts. -/
def Additive (k : ℕ) (op : Instruction) : Prop :=
  Static k op ∧ op ≠ .rtimes ∧ op ≠ .rinv ∧ op ≠ .nmul

theorem Additive.safe (h : Additive k op) (x : Value K) : Safe k op x := by
  refine ⟨h.1,?_⟩
  cases op <;> simp_all [Guard,Additive]

theorem Covered.fst (h : Covered d b x) : Covered d b x.fst := by
  cases h <;> simp only [Value.fst] <;> first | exact .unit | assumption

theorem Covered.snd (h : Covered d b x) : Covered d b x.snd := by
  cases h <;> simp only [Value.snd] <;> first | exact .unit | assumption

theorem Covered.natural (h : Covered d b x) : x.natural ≤ 2^b := by
  cases h <;> simp only [Value.natural] <;> first | exact Nat.zero_le _ | assumption

theorem Covered.integer (h : Covered d b x) : x.integer.natAbs ≤ 2^b := by
  cases h <;> simp only [Value.integer] <;> first | exact Nat.zero_le _ | assumption

theorem Covered.weight (h : Covered d b x) : RealAt d b x.weight := by
  cases h <;> simp only [Value.weight] <;> first | exact RealAt.zero .. | assumption

theorem Covered.items (h : Covered d b x) : ∀ v ∈ x.items, Covered d b v := by
  cases h <;> simp_all [Value.items]

theorem Covered.read (h : Covered d b x) (i : ℕ) : Covered d b (x.read i) := by
  cases h <;> simp only [Value.read] <;> try exact .unit
  split
  · apply_assumption
  · exact .unit

theorem Covered.pop {s : List (Value K)} (h : ∀ v ∈ s, Covered d b v) :
    Covered d b (Value.pop s) := by
  cases s with
  | nil => exact .empty
  | cons x xs =>
    exact .full (.prod (h x (List.mem_cons_self ..)) (.stack
      (fun y hy => h y (List.mem_cons_of_mem _ hy))))

theorem Covered.maybe (h : Covered d b x) (he : x.maybe = some y) : Covered d b y := by
  cases h <;> simp_all [Value.maybe]

theorem Covered.out_left (h : Covered d b x) (he : x.out = .inl y) : Covered d b y := by
  cases h <;> simp_all [Value.out] <;> subst y <;> exact .unit

theorem Covered.out_right (h : Covered d b x) (he : x.out = .inr y) : Covered d b y := by
  cases h <;> simp_all [Value.out]

theorem Covered.ofOption {v : Option (Value K)} (h : ∀ x, v = some x → Covered d b x) :
    Covered d b (Value.ofOption v) := by
  cases v with
  | none => exact .empty
  | some x => exact .full (h x rfl)

private theorem mul_bound {n m : ℕ} (hn : n ≤ 2^b) (hm : m ≤ 2^k) :
    n*m ≤ 2^(b+k) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hn hm

private theorem sum_bound {n m : ℕ} (hn : n ≤ 2^b) (hm : m ≤ 2^b) :
    n+m ≤ 2^(b+1) := by
  rw [Nat.pow_succ]
  omega

theorem step [Field K] [DecidableEq K]
    (_hd : 0 < d) (hb : d ≤ 2^b) (hx : Covered d b x) (hs : Safe k op x) :
    ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧ Covered (d*e) (b+(k+2)) (op.apply x) := by
  have small : 2^b ≤ 2^(b+k) := Nat.pow_le_pow_right (by decide) (by omega)
  have small' : 2^k ≤ 2^(b+k) := Nat.pow_le_pow_right (by decide) (by omega)
  have done' : ∀ y : Value K, Covered d (b+(k+2)) y →
      ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧ Covered (d*e) (b+(k+2)) y :=
    fun y hy => ⟨1,by decide,Nat.two_pow_pos _,by simpa only [Nat.mul_one] using hy⟩
  have same : ∀ y : Value K, Covered d b y →
      ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧ Covered (d*e) (b+(k+2)) y :=
    fun y hy => done' y (hy.mono (by omega))
  have next : ∀ y : Value K, Covered d (b+1) y →
      ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧ Covered (d*e) (b+(k+2)) y :=
    fun y hy => done' y (hy.mono (by omega))
  have index : ∀ (n : ℕ), n ≤ 2^(b+k+1) →
      ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧ Covered (K:=K) (d*e) (b+(k+2)) (.nat n) :=
    fun n hn => done' _ (.nat (hn.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  rcases hs with ⟨st, hg⟩
  cases op <;> simp only [Instruction.apply,Static,Guard] at st hg ⊢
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
    apply Covered.stack
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hx.fst
    · exact hx.snd.items _ hv
  case pop => exact same _ (.pop hx.items)
  case read => exact same _ (hx.fst.read _)
  case len | index => exact index _ (st.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  case feq | neq | fle | nle | yes | no | ile | le | lt | test => exact same _ .bit
  case inside =>
    split
    · exact same _ (.full hx)
    · exact same _ .empty
  case back => exact index _ (sum_bound (st.trans small') (hx.natural.trans small))
  case separate =>
    split
    · exact same _ (.left hx)
    · exact same _ (.right (.nat ((Nat.sub_le ..).trans hx.natural)))
  case combine =>
    exact index _ (sum_bound (hx.snd.natural.trans small)
      (by rw [Nat.mul_comm]; exact mul_bound hx.fst.natural st))
  case quotient => exact same _ (.nat ((Nat.div_le_self ..).trans hx.natural))
  case rem => exact same _ (.nat ((Nat.mod_le ..).trans hx.natural))
  case nzero => exact same _ (.nat (Nat.zero_le _))
  case oneNat => exact same _ (.nat (Nat.two_pow_pos _))
  case izero => exact same _ (.int (Nat.zero_le _))
  case ionem => exact same _ (.int (Nat.two_pow_pos _))
  case zero => exact same _ (.real (RealAt.zero ..))
  case one => exact same _ (.real (RealAt.one hb))
  case nadd => exact next _ (.nat (sum_bound hx.fst.natural hx.snd.natural))
  case nmul =>
    apply index
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ (b+k)))
    rcases hg with h|h
    · rw [Nat.mul_comm]; exact mul_bound hx.snd.natural h
    · exact mul_bound hx.fst.natural h
  case ndiv => exact same _ (.nat ((Nat.div_le_self ..).trans hx.fst.natural))
  case nmod => exact same _ (.nat ((Nat.mod_le ..).trans hx.fst.natural))
  case nsub => exact same _ (.nat ((Nat.sub_le ..).trans hx.fst.natural))
  case iadd => exact next _ (.int ((Int.natAbs_add_le ..).trans
    (sum_bound hx.fst.integer hx.snd.integer)))
  case isub =>
    apply next
    apply Covered.int
    rw [sub_eq_add_neg]
    exact (Int.natAbs_add_le ..).trans (sum_bound hx.fst.integer
      (by rw [Int.natAbs_neg]; exact hx.snd.integer))
  case add => exact next _ (.real (hx.fst.weight.add hx.snd.weight))
  case sub => exact next _ (.real (hx.fst.weight.sub hx.snd.weight))
  case rtimes =>
    have h : ∃ e : ℕ, 0 < e ∧ e ≤ 2^k ∧
        RealAt (d*e) (b+k) (x.fst.weight*x.snd.weight) := by
      rcases hg with h|h
      · rw [mul_comm]; exact hx.snd.weight.mul h
      · exact hx.fst.weight.mul h
    obtain ⟨e,he,hk,hr⟩ := h
    exact ⟨e,he,hk,(Covered.real hr).mono (by omega)⟩
  case rinv =>
    have h := (RealAt.one hb).mul hg.inv
    rw [one_mul] at h
    obtain ⟨e,he,hk,hr⟩ := h
    exact ⟨e,he,hk,(Covered.real hr).mono (by omega)⟩
  case kzero | kone | kadd | ksub | kmul | kinv => exact same _ .field

end WLMI.WeightBits

import Rank2.OnlineStrips.Prune
import Rank2.OnlineBristle.Projection

/-! Mark all requested columns in an initially blank vector. A
nonempty frame pays the linear startup once per root. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas

namespace Picks
open Address

abbrev Pad (m : ℕ) := Vector Bool (span (Line m))

def bit (x : Pad m) (i : Line m) := x[key i]'(lt _)

def put (x : Pad m) (i : Line m) : Pad m := x.set (key i) true (lt _)

theorem bit_put (x : Pad m) (i j : Line m) :
    bit (put x i) j = true ↔ i = j ∨ bit x j = true := by
  by_cases h : i=j
  · simp [bit,put,h]
  · simp [bit,put,h]

def mark (x : Pad m) (f : I → Line m) (d : Sheet m) : List I → Run (Pad m)
  | [] => .step x 8
  | i::l =>
    let j := f i
    let u := mark (put (put x j) (OnlineBristle.representative d j)) f d l
    .step u.val (u.work+64)

omit [Fintype I] in
theorem mark_price (x : Pad m) (f : I → Line m) (d : Sheet m) (l : List I) :
    (mark x f d l).work ≤ 64*l.length+8 := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [mark,Run.step,List.length_cons]
    specialize ih (put (put x (f i)) (OnlineBristle.representative d (f i)))
    omega

omit [Fintype I] in
theorem mark_test (x : Pad m) (f : I → Line m) (d : Sheet m) (l : List I)
    (q : Line m) :
    bit (mark x f d l).val q = true ↔ bit x q = true ∨
      ∃ i ∈ l, f i = q ∨ OnlineBristle.representative d (f i) = q := by
  induction l generalizing x with
  | nil => simp [mark,Run.step]
  | cons i l ih =>
    simp only [mark,Run.step,ih,bit_put,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    simp only [or_assoc,or_left_comm]

def blank (m : ℕ) : Pad m := .replicate (span (Line m)) false

@[simp] theorem bit_blank (i : Line m) : bit (blank m) i = false := by
  simp [blank,bit]

variable (x : Layout Y) (j : Ref Y) (st : OnlineCache.Stamp s j)

@[macro_inline] def bits : Run (Pad m) :=
  let u := mark (blank m) st.value x.physical st.order.items
  .step u.val (16*st.order.size+u.work+2*m+24)

theorem bits_fee : (bits x j st).work ≤ 80*st.order.size+2*m+32 := by
  have hu := mark_price (blank m) st.value x.physical st.order.items
  rw [Queue.Stream.items,List.length_ofFn] at hu
  simp only [bits,Run.step,Queue.Stream.items]
  omega

theorem bits_ok (q : Line m) :
    bit (bits x j st).val q = true ↔ q ∈ requested s.panels (some j.idx) := by
  have ht (i : RealSlot (s.panels j.idx).labels) : i ∈ st.order.items :=
    List.mem_ofFn.mpr (st.sorted.onto i)
  simp only [bits,Run.step,mark_test,bit_blank,Bool.false_eq_true,false_or,
    requested,Stands.readAt,Frame.columns,Meso.Cache.needs,
    Finset.mem_union,Finset.mem_image,true_and,st.correct,
    OnlineBristle.representative_eq x.valid,ht]
  constructor
  · rintro ⟨i,hi|hi⟩
    · exact Or.inl ⟨i,Finset.mem_univ _,hi⟩
    exact Or.inr ⟨_,⟨i,Finset.mem_univ _,rfl⟩,hi⟩
  · rintro (⟨i,_,hi⟩|⟨_,⟨i,_,rfl⟩,hi⟩)
    · exact ⟨i,Or.inl hi⟩
    · exact ⟨i,Or.inr hi⟩

end Picks
end Rank2.OnlineStrips

import Rank2.UniformDense.Tick

/-! One fresh preallocated vector. The loop carries the sole handle,
so each push writes in the reserved storage. Neither a list nor any
auxiliary circuit of a size depending on n is built first. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}

/-- 2 for the stop test and branch, 4 to invoke the body,
3 for address, write and end-of-array advance, 3 for the two
counters and back edge. -/
@[inline] def put (acc : Run (Vector α k)) (v : Run α) : Run (Vector α (k+1)) :=
  ⟨acc.val.push v.val, acc.work + v.work + (2+4+3+3), max acc.peak v.peak⟩

def filling (f : Fin n → Run α) (k r : ℕ) (h : k+r=n) (a : Run (Vector α k)) :
    Run (Vector α n) :=
  match r with
  | 0 => ⟨Vector.cast (by omega) a.val,a.work+4,a.peak⟩
  | r+1 =>
    let v := f ⟨k,by omega⟩
    filling f (k+1) r (by omega) (put a v)
termination_by structural r

/-- Charge all n reserved slots, an allocation and a handle, two
counters and a jump. Completion pays for the test and return. -/
def fill (f : Fin n → Run α) : Run (Vector α n) :=
  filling f 0 n (Nat.zero_add n) (.step (Vector.emptyWithCapacity n) (n+5))

def fillW (n w : ℕ) := n*(w+13)+9

variable {f f' : Fin n → Run α} {P : Fin n → α → Prop}

private theorem filling_ok (hf : ∀ i, Post (f i) w b (P i))
    (k r : ℕ) (h : k+r=n) (a : Run (Vector α k))
    (ha : ∀ j : ℕ, ∀ hj : j < k, P ⟨j,by omega⟩ a.val[j])
    (hb : a.peak ≤ b) :
    Post (filling f k r h a) (a.work+r*(w+12)+4) b
      (fun z => ∀ i : Fin n, P i (z.get i)) := by
  induction r generalizing k with
  | zero =>
    rw [filling]
    refine ⟨?_,by simp,hb⟩
    intro i
    change P i (Vector.cast (show k = n by omega) a.val)[i.val]
    rw [Vector.getElem_cast]
    exact ha i.val (by omega)
  | succ r ih =>
    rw [filling]
    let i : Fin n := ⟨k,by omega⟩
    let d := put a (f i)
    have hd : ∀ j : ℕ, ∀ hj : j < k+1, P ⟨j,by omega⟩ d.val[j] := by
      intro j hj
      change P _ (a.val.push (f i).val)[j]
      by_cases hl : j < k
      · rw [Vector.getElem_push_lt hl]
        exact ha _ hl
      have he : j=k := by omega
      subst j
      rw [Vector.getElem_push_eq]
      exact (hf i).val
    apply (ih (k+1) (by omega) d hd (max_le hb (hf i).peak)).mono _ le_rfl
    change a.work + (f i).work + 12 + r*(w+12)+4 ≤ _
    rw [Nat.succ_mul]
    have := (hf i).work
    omega

theorem fill_ok (hf : ∀ i, Post (f i) w b (P i)) :
    Post (fill f) (fillW n w) b (fun z => ∀ i : Fin n, P i (z.get i)) := by
  apply (filling_ok hf 0 n _ (.step (Vector.emptyWithCapacity n) (n+5))
    (by intro j hj; omega) (Nat.zero_le _)).mono _ le_rfl
  simp only [Run.step,fillW,Nat.mul_add]
  omega

private theorem filling_same (hf : ∀ i, Same (f i) (f' i))
    (k r : ℕ) (h : k+r=n) {a a' : Run (Vector α k)} (ha : Same a a') :
    Same (filling f k r h a) (filling f' k r h a') := by
  induction r generalizing k with
  | zero =>
    rw [filling,filling,ha.val,ha.work]
    exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [filling,filling]
    apply ih
    let i : Fin n := ⟨k,by omega⟩
    unfold put
    rw [ha.val,ha.work,(hf i).val,(hf i).work]
    exact ⟨rfl,rfl⟩

theorem fill_same (hf : ∀ i, Same (f i) (f' i)) : Same (fill f) (fill f') :=
  filling_same hf 0 n _ (Same.refl _)

end Rank2.UniformDense

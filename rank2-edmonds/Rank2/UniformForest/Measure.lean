import Rank2.UniformForest.Grouping

/-! Variable-cost vector fills. A staging pass may have a mixture of
cheap labels and expensive selectors, hence the exact sum and maximum. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

namespace Measure

def before (n k : ℕ) := Finset.univ.filter (fun i : Fin n => i.val < k)

theorem advance (i : Fin n) :
    before n (i.val+1) = insert i (before n i.val) := by
  ext j
  simp [before,Fin.ext_iff]
  omega

theorem prior (i : Fin n) : i ∉ before n i.val := by simp [before]

@[simp] theorem before_zero (n : ℕ) : before n 0 = ∅ := by ext;simp [before]
@[simp] theorem before_self (n : ℕ) : before n n = Finset.univ :=
  Finset.filter_true_of_mem (fun i _ => i.isLt)

variable (f : Fin n → Run α)

def work (k : ℕ) := n+5 + (∑ i ∈ before n k, (f i).work) + k*12
def peak (k : ℕ) := (before n k).sup (fun i => (f i).peak)

theorem exact_fill (k t : ℕ) (h : k+t=n) (a : Run (Vector α k))
    (ha : a.work = work f k) (hp : a.peak = peak f k) :
    (filling f k t h a).work = work f n+4 ∧ (filling f k t h a).peak = peak f n := by
  induction t generalizing k with
  | zero =>
    simp only [Nat.add_zero] at h
    subst k
    rw [filling]
    exact ⟨congrArg (·+4) ha,hp⟩
  | succ t ih =>
    rw [filling]
    let i : Fin n := ⟨k,by omega⟩
    have he : before n (k+1) = insert i (before n k) := advance i
    apply ih
    · change a.work+(f i).work+12 = _
      rw [ha,work,work,he,Finset.sum_insert (prior i)]
      dsimp only [i]
      omega
    · change max a.peak (f i).peak = _
      rw [hp,peak,peak,he,Finset.sup_insert]
      exact max_comm ..

theorem totals :
    (fill f).work = (∑ i, (f i).work)+13*n+9 ∧
    (fill f).peak = Finset.univ.sup (fun i => (f i).peak) := by
  have he := exact_fill f 0 n (Nat.zero_add n) (.step (Vector.emptyWithCapacity n) (n+5))
    (by simp [Run.step,work]) (by simp [Run.step,peak])
  simp only [fill,work,peak,before_self] at he ⊢
  exact ⟨by omega,he.2⟩

theorem value (i : Fin n) : (fill f).val.get i = (f i).val := by
  let w := Finset.univ.sup (fun i => (f i).work)
  let b := Finset.univ.sup (fun i => (f i).peak)
  exact (fill_ok (f:=f) (w:=w) (b:=b) (P:=fun j x => x=(f j).val)
    (fun j => ⟨rfl,Finset.le_sup (f:=fun i => (f i).work) (Finset.mem_univ j),
      Finset.le_sup (f:=fun i => (f i).peak) (Finset.mem_univ j)⟩)).val i

end Measure
end Rank2.UniformForest

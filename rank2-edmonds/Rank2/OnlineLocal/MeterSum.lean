import Rank2.OnlineLocal.Records
import Rank2.OnlineLocal.Dispatch
import Rank2.UniformForest.Saved

/-! Counting an arbitrary displayed mask and computing the binary
logarithm by doubling and counting thresholds. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Layers
open Online
open Forest (count)
variable {m p n k : ℕ}

def subtotal (f : Fin n → Run ℕ) : (k : ℕ) → k ≤ n → Run ℕ
  | 0,_ => .step 0 6
  | i+1,h =>
    let a := subtotal f i (by omega)
    let b := f ⟨i,h⟩
    ⟨a.val+b.val,a.work+b.work+16,max a.peak b.peak⟩

theorem subtotal_ok (f : Fin n → Run ℕ) (hf : ∀ i, (f i).peak = 0) (k : ℕ) (hk : k ≤ n) :
    (subtotal f k hk).val = ∑ i : Fin k, (f (i.castLE hk)).val ∧
    (subtotal f k hk).work = (∑ i : Fin k, (f (i.castLE hk)).work) + 16*k+6 ∧
    (subtotal f k hk).peak = 0 := by
  induction k with
  | zero => simp [subtotal,Run.step]
  | succ k ih =>
    obtain ⟨hv,hw,hp⟩ := ih (by omega)
    rw [subtotal,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    dsimp only
    rw [hv,hw,hp,hf]
    refine ⟨rfl,?_,rfl⟩
    change ((∑ i : Fin k, (f ⟨i.val,by omega⟩).work) + 16*k+6 +
      (f ⟨k,hk⟩).work + 16) =
      ((∑ i : Fin k, (f ⟨i.val,by omega⟩).work) + (f ⟨k,hk⟩).work) + 16*(k+1)+6
    omega

def gather (f : Fin n → Run ℕ) := subtotal f n le_rfl

theorem gather_ok (f : Fin n → Run ℕ) (hf : ∀ i, (f i).peak = 0) :
    (gather f).val = ∑ i, (f i).val ∧
    (gather f).work = (∑ i, (f i).work)+16*n+6 ∧ (gather f).peak = 0 := by
  simpa only [gather,Fin.castLE_refl] using subtotal_ok f hf n le_rfl

def tally (s : Support m) := gather fun i => Run.step (if s i then 1 else 0) 16

theorem tally_ok (s : Support m) :
    (tally s).val = count s ∧ (tally s).work = 32*m+6 ∧ (tally s).peak = 0 := by
  obtain ⟨hv,hw,hp⟩ := gather_ok (fun i => Run.step (if s i then 1 else 0) 16) (fun _ => rfl)
  refine ⟨hv.trans (Forest.Charge.sum_unit s),hw.trans ?_,hp⟩
  simp only [Run.step,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  omega

def length : List ℕ → Run ℕ
  | [] => .step 0 4
  | _::l =>
    let v := length l
    ⟨v.val+1,v.work+8,v.peak⟩

theorem length_ok (l : List ℕ) :
    (length l).val = l.length ∧ (length l).work = 8*l.length+4 ∧ (length l).peak = 0 := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons _ l ih =>
    simp [length,ih.1,ih.2.1,ih.2.2,Nat.mul_succ]

def binary (n : ℕ) : Run ℕ :=
  let x := Sparse.thresholds (n-1)
  let y := length x.val
  ⟨y.val-1,x.work+y.work+12,max x.peak y.peak⟩

theorem binary_ok (n : ℕ) : (binary n).val = Nat.log 2 n ∧ Charge (binary n) (price n) := by
  obtain ⟨hl,hw,hp⟩ := Sparse.thresholds_ok (n-1)
  have hd : Sparse.levels (n-1) = Nat.log 2 n + 1 := PeelRun.width_eq _
  have hm := Sparse.levels_mono (Nat.sub_le n 1)
  refine ⟨?_,?_,?_⟩ <;>
    simp only [binary,(length_ok _).1,(length_ok _).2.1,(length_ok _).2.2,hl,cuts_length,hp,
      price,max_self] <;> omega

end Rank2.OnlineLocal.Layers

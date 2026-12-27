import WLMI.Circuits.Coefficients
import WLMI.Height.Sampling
import WLMI.PivotBits.Affine

/-!
# Interpolation, including repeated nodes

All intermediate coefficients in a Lagrange row have a joint bound.
Inversion at zero is the total field operation. No validity test, or
even distinctness of the randomly supplied nodes, is assumed.
-/
noncomputable section
namespace WLMI.FormulaBits
open Height PivotBits Design.Nodes
variable {K : Type} [Field K] {g : Gauge K} {v : ℕ → K} {b m n l : ℕ}

def Nodes (v : ℕ → K) (x : K) := ∃ j, v j = x
def Pool (v : ℕ → K) (i n : ℕ) (x : K) :=
  Nodes v x ∨ ∃ j < n, (v i - v j)⁻¹ = x

theorem binary_nodes {s : Flag.Alphabet K l} (h : Letters g s b)
    (w : ℕ → Fin l → Bool) :
    Joint g (Nodes (fun i => Flag.letter s (w i))) (b+l) := by
  obtain ⟨d,hd,hs,hx⟩ := h.all
  refine ⟨d,hd,hs,?_⟩
  rintro _ ⟨i,rfl⟩
  exact hx _

theorem node_gap (h : Joint g (Nodes v) b) (i j : ℕ) :
    Joint g (fun x => (v i - v j)⁻¹ = x) (b+1) := by
  obtain ⟨d,hd,hs,hx⟩ := h
  by_cases hz : v i - v j = 0
  · refine ⟨d,hd,g.mono (by omega) hs,?_⟩
    rintro _ rfl
    rw [hz,inv_zero,mul_zero]
    exact g.zero _
  refine ⟨d*(v i-v j),mul_ne_zero hd hz,?_,?_⟩
  · rw [sub_eq_add_neg, mul_add, mul_neg]
    exact g.plus (hx _ ⟨i,rfl⟩) (g.neg (hx _ ⟨j,rfl⟩))
  rintro _ rfl
  rw [mul_inv_cancel_right₀ hz]
  exact g.mono (by omega) hs

theorem pool (h : Joint g (Nodes v) b) (i n : ℕ) :
    Joint g (Pool v i n) (b+n*(b+1+g.loss)) := by
  induction n with
  | zero =>
    rw [zero_mul,add_zero]
    exact h.sub fun x hx => hx.elim id (by rintro ⟨j,hj,_⟩; omega)
  | succ n ih =>
    rw [Nat.succ_mul,← add_assoc,← add_assoc]
    apply (ih.both (node_gap h i n)).sub
    rintro x (hx | ⟨j,hj,hn⟩)
    · exact .inl (.inl hx)
    by_cases e : j = n
    · exact .inr (e ▸ hn)
    exact .inl (.inr ⟨j,by omega,hn⟩)

theorem entry_gate (v : ℕ → K) (S : K → Prop) (i : ℕ) (hm : m ≤ n) (k : ℕ) :
    Gate S (Pool v i n) (3*m) ((partialBasis v i m).coeff k) := by
  induction m generalizing k with
  | zero =>
    rw [mul_zero,Design.Nodes.start]
    exact Gate.indicator _
  | succ m ih =>
    rw [update,Nat.mul_succ]
    split
    · exact (ih (by omega) k).mono (by omega)
    have ha : Gate S (Pool v i n) (3*m+1)
        (if k=0 then 0 else (partialBasis v i m).coeff (k-1)) := by
      split
      · exact Gate.zero.mono (Nat.zero_le _)
      · exact (ih (by omega) _).pad
    rw [sub_eq_add_neg _ ((partialBasis v i m).coeff k * v m),mul_comm ((partialBasis v i m).coeff k)]
    exact (ha.add (((ih (by omega) k).mul (.inl ⟨m,rfl⟩)).neg)).mul
      (.inr ⟨m,by omega,rfl⟩)

def RowCells (v : ℕ → K) (i n : ℕ) (x : K) :=
  ∃ m ≤ n, ∃ k, (partialBasis v i m).coeff k = x

def rowBudget (g : Gauge K) (b n : ℕ) :=
  (3*n+3)*(b+n*(b+1+g.loss)+g.loss+1)

theorem empty (g : Gauge K) : Joint g (fun _ => False) 0 :=
  ⟨1,one_ne_zero,g.one,fun _ h => False.elim h⟩

theorem row_gates (h : Joint g (Nodes v) b) (i n : ℕ) :
    Joint g (RowCells v i n) (rowBudget g b n) := by
  unfold rowBudget
  rw [← zero_add ((3*n+3)*_)]
  apply (empty g).advance (pool h i n)
  rintro _ ⟨m,hm,k,rfl⟩
  exact (entry_gate v _ i hm k).mono (by omega)

theorem all_coefficients (h : Joint g (Nodes v) b) (r n : ℕ) :
    Joint g (fun x => ∃ i < r, RowCells v i n x) (r*(rowBudget g b n+g.loss)) := by
  induction r with
  | zero =>
    rw [zero_mul]
    apply (empty g).sub
    rintro _ ⟨i,hi,_⟩
    omega
  | succ r ih =>
    rw [Nat.succ_mul,← add_assoc]
    apply (ih.both (row_gates h r n)).sub
    rintro x ⟨i,hi,hx⟩
    by_cases e : i = r
    · exact .inr (e ▸ hx)
    exact .inl ⟨i,by omega,hx⟩
end WLMI.FormulaBits

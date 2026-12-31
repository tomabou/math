import Rank2.Forest.Lift
import Rank2.Forest.Flags
import Rank2.Forest.ColumnSearch
import Rank2.Forest.Bank

/-! Eliminating a single panel. Read the actual support of the inverse
using at most one charged zero test per inverse entry. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Thin
open Matrix Elim Code Run

variable {I J K : Type} [Field K] [DecidableEq K] [Fintype I]
    {A B : Wire} {x : A K} {g : Gauge K} {n w h v b H : ℕ}
    {M : Matrix I J K} {m : Bank A I J} {S : Finset J}

abbrev Pool (I J : Type) := (S : Finset J) → Solve I S

def Solves (q : Pool I J) (n w H : ℕ) :=
  ∀ S : Finset J, S.card ≤ 2*n → Gauss (q S) w (8*n) H

def panel (m : Bank A I J) (q : Pool I J) (S : Finset J) :=
  Code.seq (matrix (fun i j => m i (elem S j))) (q S)

def panelH (n h H : ℕ) := max h (limit (8*n) h H)
def panelW (n w : ℕ) := 60*(n*n)+w

variable {q : Pool I J}

theorem panel_meets (hm : Delivers g m x M 4 h)
    (hq : Solves q n w H) (hn : 0 < n) (hi : Fintype.card I ≤ n) (hs : S.card ≤ 2*n) :
    ∃ r P, Meets ((panel m q S).run (height g) x) (r,P) (panelW n w) (panelH n h H) ∧
      Pivot (cols M S) r P := by
  obtain ⟨r,P,hp,hv⟩ := hq S hs K g h (cols M S) (hm.small.submatrix id (elem S))
  have he := seq_meets (hm.rows id (elem S)).pack hp
  refine ⟨r,P,he.weaken ?_ (by unfold panelH; omega),hv⟩
  have ht := Code.area (n := 2*n) (by omega)
    (show Fintype.card I ≤ 2*n by omega)
    (show Fintype.card S ≤ 2*n by simpa using hs) (show 4 ≤ 9 by decide)
  unfold panelW
  exact Nat.add_le_add_right (ht.trans (by ring_nf; omega)) _

variable [Fintype J] [DecidableEq J] [DecidableEq I] {R : B K → Prop}
    {P : Matrix J I K} {r : ℕ}

def entries : J × I → Code (Both A (Answer I J)) Flag :=
  fun p => Branch.nz (Code.get (.seq .snd .snd) p.1 p.2)

def actualFlags (P : Matrix J I K) : J × I → Bool := fun p => decide (P p.1 p.2 ≠ 0)

omit [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq I] in
theorem actual_pattern (P : Matrix J I K) : Pattern P (actualFlags P) :=
  fun _ _ => decide_eq_true_iff

omit [DecidableEq J] [DecidableEq I] in
theorem entries_meets (x : A K) (r : ℕ) (P : Matrix J I K)
    (g : Gauge K) (p : J × I) :
    Meets ((entries p).run (height g) (x,r,P)) (actualFlags P p) 7 0 := by
  by_cases he : P p.1 p.2 = 0 <;>
    simp [entries,Branch.nz,actualFlags,Code.get,atIdx,Code.run,Meets,Run.pure,Run.step,he]
def reduce (m : Bank A I J) (q : Pool I J) (S : Finset J) (k : Finset J → Code A B) :
    Code A B :=
  .keep (panel m q S)
    (Position.applyTo entries fun U => .seq .fst (k (U.image (elem S))))

def reduceW (n w : ℕ) := 80*(n*n)+w

theorem reduce_runs {k : Finset J → Code A B}
    (hm : Delivers g m x M 4 h)
    (hq : Solves q n w H) (hn : 0 < n) (hi : Fintype.card I ≤ n) (hs : S.card ≤ 2*n)
    (hk : ∀ T, T.card ≤ n → Covers M T S → Runs g (k T) x R v b) :
    Runs g (reduce m q S k) x R (reduceW n w + v) (max (panelH n h H) b) := by
  obtain ⟨r,P,hp,hv⟩ := panel_meets hm hq hn hi hs
  obtain ⟨hsize,hc⟩ := select_valid hv (actual_pattern P)
  obtain ⟨z,hz,hr⟩ := hk _ (hsize.trans hi) hc
  have hf : Meets ((Code.fst (A := A) (B := Answer I S)).run (height g) (x,r,P)) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have he := Position.apply_runs (k := fun U => .seq .fst (k (U.image (elem S))))
    (P := fun y => y = z) (entries_meets x r P g) ⟨z,seq_meets hf hz,rfl⟩
  rw [Fintype.card_coe] at he
  obtain ⟨z,he,rfl⟩ := he
  have hle := Nat.mul_le_mul hs hi
  exact ⟨z,(keep_meets hp he).weaken (by unfold panelW reduceW; ring_nf at hle ⊢; omega)
    (by omega),hr⟩

end Rank2.Forest.Thin

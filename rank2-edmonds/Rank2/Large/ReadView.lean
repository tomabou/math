import Rank2.Large.Order
import Rank2.Large.RowLookup

/-! Exact read work for the rectangular group extractions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Code Run Transfer Scheme

variable {m a b d f l n N : ℕ} {I J K O : Type} [Field K] [DecidableEq K]
  [Fintype O] [Online.Address O] [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {p : Zones (Fin m)} {g : Gauge K} {α : Site m I J} {x : Snapshot α K}
  {B E F : Finset (Line m)} {U : Finset J} {P : Matrix (Line m) (Line m) K}
  {V : Submodule K (Line m → K)} {G : Finset (Fin m)}
  {L : Matrix O (Line m) K} {z : Fin d → K}

omit [Fintype O] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem contains_ok {W : Wire} (G : Finset (Fin m)) (j : Fin m) (h : K → ℕ) (x : W K) :
    Tests (contains G j) h x (j ∈ G) (G.card*10+1) 0 := by
  have ht := anyAllL_spec (P := fun i => i = j) (fun i : Fin m =>
    ((Tests.num i.val j.val h x).and (Tests.num j.val i.val h x)).iff
      (le_antisymm_iff.symm.trans Fin.ext_iff.symm)) (Online.ordered G)
  rw [Online.length_ordered] at ht
  exact ht.iff (by simp)

omit [Fintype O] [Online.Address O] [Online.Address I] [Online.Address J] in
theorem read_entry (x : Snapshot α K) (g : Gauge K) (L : Matrix O (Line m) K)
    (z : Fin d → K) (hp : Chart P F V) (hv : Divided p V) (h : p.Valid a)
    (hg : Closed p G) (hs : coords G ⊆ B) (i : Line G.card) (j : U ⊕ E) :
    Meets ((readEntry (CompactIndex.canonical G) hs i j).run (height g) (x.input L z B E U P))
      (localTask x G E U P i j) (G.card*10+6) 2 := by
  cases j with
  | inl j =>
    rw [← locate_right x hs]
    exact ⟨rfl,show 4 ≤ G.card*10+6 by omega,Nat.zero_le _⟩
  | inr j =>
    rw [locate_action x hp hv h hg hs]
    have ht := contains_ok G j.val.1 (height g) (W := BatchInput d O B E U)
      (x.input L z B E U P)
    by_cases hj : j.val.1 ∈ G
    · rw [ite_eq_left hj]
      refine (Code.cond_meets (ht.yes hj) (w' := 1) (b' := 2) ?_).weaken (by omega) le_rfl
      exact ⟨rfl,le_rfl,height_zero g⟩
    · rw [ite_eq_right hj]
      exact Code.cond_meets (ht.no hj) (w' := 4) (b' := 2) ⟨rfl,le_rfl,Nat.zero_le _⟩

def readCost (f n N : ℕ) := 6*(n*n) + n*(N*9+1) +
  (matCost f n 4 + (matCost n n 4 + matCost n N (n*10+6)))

omit [Online.Address O] [Online.Address I] [Online.Address J] in
theorem localCode_ok (x : Snapshot α K) (g : Gauge K) (L : Matrix O (Line m) K)
    (z : Fin d → K) (hp : Chart P F V) (hv : Divided p V) (h : p.Valid a)
    (hg : Closed p G) (hs : coords G ⊆ B) (ho : Fintype.card O ≤ f)
    (hn : Fintype.card (Line G.card) ≤ n) (hu : Fintype.card (U ⊕ E) ≤ N)
    (hb : Fintype.card B ≤ N) :
    Meets ((localCode G B).run (height g) (x.input L z B E U P))
      (L*(axis K G)ᵀ,z,localM G x.center,localTask x G E U P) (readCost f n N) 2 := by
  let y := x.input L z B E U P
  have h₁ : Reads g (Code.fst : Code (BatchInput d O B E U) _) y L 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.seq .snd .fst : Code (BatchInput d O B E U) _).run
      (height g) y) z 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Reads g (Code.seq .snd (.seq .snd .fst) : Code (BatchInput d O B E U) _) y
      (sectionM x.center B) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₄ := matrix_meets (g := g) (x := y) (M := localTask x G E U P)
    (f := readEntry (CompactIndex.canonical G) hs) (read_entry x g L z hp hv h hg hs)
  have hf := seq_meets h₁ (rectangular_take g L id (label G))
  have hh := seq_meets h₃ (rectangular_take g _ (compactRow hs) (compactRow hs))
  have he : (sectionM x.center B).submatrix (compactRow hs) (compactRow hs) =
      localM G x.center := Matrix.ext (locate_inner x hs)
  rw [he] at hh
  rw [mul_axis]
  have hc := CompactIndex.compute_ok G (height g) (W := BatchInput d O B E U) y
  have hr := addresses_ok (CompactIndex.canonical G) hs hn hb (height g)
    (W := BatchInput d O B E U) y
  have hm := pair_meets hf (pair_meets h₂ (pair_meets hh h₄))
  have hv' := hc.route (f := fun t => (addresses t B).route (byAddress t))
    (hr.route (f := byAddress _) hm)
  refine hv'.weaken ?_ (by decide)
  rw [← Nat.add_assoc]
  simp only [Nat.zero_add]
  have hg' : G.card ≤ n := by rw [line_size] at hn; omega
  exact Nat.add_le_add (Nat.add_le_add_right (CompactIndex.fee_le hn) _) (Nat.add_le_add (matCost_mono ho hn le_rfl)
    (Nat.add_le_add (matCost_mono hn hn le_rfl)
      (matCost_mono hn hu (Nat.add_le_add_right (Nat.mul_le_mul_right _ hg') _))))

end Rank2.Large.Site

import Rank2.Forest.Chunks

/-! Rectangular elimination with work linear in the long dimension. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Thin
open Elim Code Run

variable {I J K : Type} [Field K] [DecidableEq K] [Fintype I]
    [Fintype J] [DecidableEq J] {n w H h : ℕ} {g : Gauge K}
    {M : Matrix I J K} {S : Finset J} {q : Pool I J}

def restore (I : Type) [Fintype I] (S : Finset J) : Code (Answer I S) (Answer I J) :=
  .pair .fst (matrix fun j i =>
    if h : j ∈ S then get .snd ⟨j,h⟩ i else .lit false)

theorem restore_meets (g : Gauge K) (r : ℕ) (P : Matrix S I K) :
    Meets ((restore I S).run (height g) (r,P))
      (r,inject S P) (matCost (Fintype.card J) (Fintype.card I) 4) 2 := by
  have hfst : Meets ((Code.fst (A := Index) (B := Mat S I)).run (height g) (r,P)) r 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hsnd : Reads g (Code.snd (A := Index)) (r,P) P 0 2 := ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hr : Reads (A := Answer I S) g (matrix fun j i => if h : j ∈ S then get .snd ⟨j,h⟩ i else .lit false)
      (r,P) (inject S P) (matCost (Fintype.card J) (Fintype.card I) 4) 2 := by
    apply matrix_meets
    intro j i
    by_cases hj : j ∈ S
    · rw [dite_eq_left hj,injected P ⟨j,hj⟩]
      exact get_meets _ _ hsnd
    · rw [dite_eq_right hj, off P hj]
      exact ((Gives.zero (A := Answer I S) g (r,P)).meets).weaken (by decide) le_rfl
  exact (pair_meets hfst hr).weaken (by omega) (by omega)

def last (q : Pool I J) (S : Finset J) : Solve I J :=
  .seq (panel (Code.get .arg) q S) (restore I S)

theorem last_runs (hm : Small g h M) (hq : Solves q n w H)
    (hn : 0 < n) (hi : Fintype.card I ≤ n) (hs : S.card ≤ n) (hc : Covers M S Finset.univ) :
    Runs g (last q S) M (fun z => Pivot M z.1 z.2)
      (panelW n w + Fintype.card J * (8*n)) (panelH n h H) := by
  have hr : Reads g Code.arg M M 0 h := ⟨rfl,le_rfl,Nat.zero_le _⟩
  obtain ⟨r,P,hp,hv⟩ := panel_meets (Delivers.read hr hm) hq hn hi (hs.trans (by omega))
  exact ⟨_,(seq_meets hp (restore_meets g r P)).weaken
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
    (by unfold panelH limit; omega),pivot_inject hv hc⟩

variable [DecidableEq I]

def solver (q : Pool I J) (n : ℕ) : Solve I J :=
  scan (Code.get .arg) q (last q) (chunks J n) ∅

def effort (j n w : ℕ) :=
  (j/n+1) * reduceW n w + (panelW n w + j * (8*n))

theorem gauss (hq : Solves q n w H) (hn : 0 < n) (hi : Fintype.card I ≤ n) :
    Gauss (solver q n) (effort (Fintype.card J) n w) (8*n) H := by
  intro K _ _ g h M hm
  have hr : Reads g Code.arg M M 0 h := ⟨rfl,le_rfl,Nat.zero_le _⟩
  obtain ⟨hh,hr',hl⟩ := chunks_spec (J := J) hn
  have hc : Covers M ∅ ∅ := by simp [Covers]
  have hk := scan_runs (Delivers.read hr hm) hq hn hi hl
    (by simp : (∅ : Finset J).card ≤ n) hc (k := last q) (B := Answer I J) (R := fun z => Pivot M z.1 z.2)
    (v := panelW n w + Fintype.card J * (8*n)) (b := panelH n h H)
    (fun S hs hc => last_runs hm hq hn hi hs (by simpa [hh] using hc))
  obtain ⟨⟨r,P⟩,hp,hv⟩ := hk
  have hl : h ≤ vol (8*n) h := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨r,P,hp.weaken (Nat.add_le_add_right ?_ _) (by unfold panelH limit; omega),hv⟩
  exact Nat.mul_le_mul_right _ hr'

end Rank2.Forest.Thin

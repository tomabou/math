import Rank2.OnlineThin.Chunks
import Rank2.OnlineThin.Scan

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J]
    {h : ℕ} [Field K] [DecidableEq K] {g : Gauge K} {M : Matrix I J K}
    {S U : Finset J} {q : Pool I J} {r : ℕ} {v : ℕ}
    {R : (Answer I J) K → Prop}

noncomputable def solver (C : UniformMM.Config) (n : ℕ) (I J : Type)
    [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J] : Solve I J :=
  reserve (Fintype.card J+1) (scan (pool C n I J) (chunks J n) ∅)

def effort (j n w : ℕ) :=
  3*(j+1)+((j/n+1) * reduceW n w + (panelW n w + j * (16*n)))

theorem gauss {C : UniformMM.Config}
    (hq : Solves (pool C n I J) n w H) (hn : 0 < n) (hi : Fintype.card I ≤ n) :
    Gauss (solver C n I J) (effort (Fintype.card J) n w) (8*n) H := by
  intro K _ _ g h M hm
  obtain ⟨hh,hr,hl⟩ := chunks_spec (J := J) hn
  have hc : Covers M ∅ ∅ := by simp [Covers]
  obtain ⟨⟨r,P⟩,hp,hv⟩ := scan_runs hm hq hn hi hl
    (by simp : (∅ : Finset J).card ≤ n) hc (by simp [hh])
  have hl : h ≤ vol (8*n) h := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨r,P,(reserve_ok (Fintype.card J+1) hp).weaken
    (Nat.add_le_add_left (Nat.add_le_add_right ?_ _) _) (by unfold panelH Elim.limit;omega),hv⟩
  exact Nat.mul_le_mul_right _ hr

variable [Listing I] [Listing J]

@[noinline, nospecialize] def solverEC (C : UniformMM.Config) (n : ℕ) (I J : Type)
    [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J]
    [Listing I] [Listing J] (hi : Listing.fee I ≤ 64) (hj : Listing.fee J ≤ 64) :
    EC (solver C n I J) basisCost 1024 := by
  obtain ⟨hv,hw,hp⟩ := splitRun_ok (J:=J) n
  -- The input header may carry an eager copy of the column enumeration.
  have hb := (Nat.add_le_add_right hw (indexCost (Fintype.card J))).trans
    (list_extra (Nat.le_succ _))
  refine (fund (a:=1024)
    (fun _ => Online.tick (splitRun J n) (indexCost (Fintype.card J))) hv hb hp (by omega)
    ?_ (by unfold basisCost;omega)).up (by decide)
  intro l hl
  rw [← hl]
  exact scanEC C n hi hj l ∅

end Rank2.OnlineThin


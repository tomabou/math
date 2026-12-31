import NR53.LapwingCode
import NR53.RollWidth
import NR53.BundleSeedFlags

/-! The capacity is chosen for n axes and k transitions. Enlarging the height increases the initialization bound only logarithmically. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {book₀ : Log.Book}

def scanHeight (n k : ℕ) := horizon (n+k)

theorem height_room (n k : ℕ) : runway n (n+1) k ≤ OrderTree.limit (scanHeight n k) := by
  refine le_trans ?_ (horizon_fit (n:=n+k) (b:=n+1) (k:=k) (by omega) (by omega))
  unfold runway
  gcongr <;> omega

theorem height_wide (n k : ℕ) : n ≤ 2^scanHeight n k :=
  (Nat.le_add_right _ _).trans (horizon_wide _)

def nameTimeCost (n k : ℕ) := (n+2)*(logFactor (n+k))^2

theorem height_cost (n k : ℕ) :
    Log.fillCost n (scanHeight n k) ≤ 180000*nameTimeCost n k := by
  have h := Nat.pow_le_pow_left (horizon_log (n+k)) 2
  unfold Log.fillCost perInsert scanHeight nameTimeCost
  exact (Nat.mul_le_mul_left (n+2) (Nat.mul_le_mul_left 32 h)).trans_eq (by ring)

theorem height_ready (n k : ℕ) : n+1 ≤ OrderTree.limit (scanHeight n k) :=
  le_trans (by unfold runway;omega) (height_room n k)

theorem height_fits (l : book₀.1.2 ≤ n+1) (k : ℕ) :
    runway n book₀.1.2 k ≤ OrderTree.limit (scanHeight n k) := by
  apply le_trans _ (height_room n k)
  unfold runway
  omega

theorem height_code (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (ℕ × ℕ) ℕ) (C : ℕ), ∀ n k,
      (p.run (n,k)).1 = scanHeight n k ∧ (p.run (n,k)).2 ≤ C*logFactor (n+k) := by
  obtain ⟨p,C,g⟩ := horizon_code F
  refine ⟨.seq .inc p,1+C,fun n k => ?_⟩
  have t : (p.run (n+k)).2 ≤ C*logFactor (n+k) := by
    exact_mod_cast (show ((p.run (n+k)).2:ℝ) ≤ C*(logFactor (n+k):ℝ) from (g (n+k)).2)
  simp only [Code.run,add_mul,one_mul]
  exact ⟨(g _).1,Nat.add_le_add (logFactor_pos _) t⟩

/-! Compute the initial tree directly from side counts and ordinal flags. The future number of edits is not part of the input. -/
theorem tree_at_height (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (ℕ × Carried F) Log.Book) (C : ℕ),
      ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {ρ base z}, w.Initialized ρ base z → ∀ k,
      let q := p.run (k,priorState z)
      (∃ S, Log.Loaded n (scanHeight n k) w.ranksIn w.dye ρ q.1 S) ∧
      q.2 ≤ C * nameTimeCost n k := by
  obtain ⟨p,K,q⟩ := seed_program F
  obtain ⟨r,C,g⟩ := Log.fill_program F
  obtain ⟨s,E,e⟩ := height_code F
  let size : Code F (ℕ × Carried F) ℕ :=
    .seq .snd (.seq .fst (.seq .snd (.seq .snd .fst)))
  refine ⟨.seq (.pair (.seq (.pair size .fst) s) (.seq .snd p)) r,
    E+K+C*180000,?_⟩
  intro n U H _ D R x P w ρ base z h k
  obtain ⟨u,b⟩ := g (seed_placed h) (height_ready n k)
  obtain ⟨l,t⟩ := q (priorState z)
  have a : (p.run (priorState z)).1 =
      ((n,(toSeed (priorState z)).1.2),(toSeed (priorState z)).2) :=
    l.trans (Prod.ext (Prod.ext (seed_size h) rfl) rfl)
  have j : (priorState z).1.2.2.1 = n := seed_size h
  have y : n+1 ≤ nameTimeCost n k :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (logFactor_pos _) 2))
  have f : logFactor (n+k) ≤ nameTimeCost n k :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [j] at t
  simp only [size,Code.run,zero_add,add_zero]
  rw [j,a,(e n k).1]
  refine ⟨u,?_⟩
  rw [Nat.add_mul,Nat.add_mul,mul_assoc C]
  exact Nat.add_le_add (Nat.add_le_add ((e n k).2.trans (Nat.mul_le_mul_left E f))
    (t.trans (Nat.mul_le_mul_left K y))) (b.trans (Nat.mul_le_mul_left C (height_cost n k)))

end NR53.Front.Look.ScanEnv

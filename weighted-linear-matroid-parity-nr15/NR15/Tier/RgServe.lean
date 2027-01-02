import NR15.Tier.RfScope
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw.Fast
open Matrix Finset Module Skew Substitute Substitute.Pool Wedge.Recover
open NR53.Recovery NR53.Branched
open NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Recovery.Mid.Fir
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n k v : ℕ} {δ : ℝ} {J : Type*} {T : J → ℝ}
  {B : Base V n} {D : V → Act F n} {d : Desk F} {u : Supply F}
  {Γ : V → Upper (Fin n)} {O : V → FamilyOut F (Fin n)}
  {U : V → Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {root : Fin n → Fin n} {s : Fin n → Bool}
  {solver : Book.Solver F} {C : ℕ}

open NR53.Recovery.Mid.Fir.Fast NR15.Tier.Track
variable {O₀ : V → FamilyOut F (Fin n)}
  {Q : V → Tagged F (Fin n) (Fin n)} {Δ : Finset (Fin n)}
  {b : Wedge.Ext F (Fin n → F)} {S : Set V}
  {w : V → Fin u.1.2.1} {m t : V → ℕ}

variable {x : NR53.Recovery.Mid.Fir.Fast.Deck F} {h : Kit n u}


abbrev Query (F : Type) := NR53.Recovery.Mid.Fir.Fast.Deck F × Desk F

def extractAll (solver : Book.Solver F) (x : Query F) :=
  Blocks.extract solver (task x.1 x.2)

def ledgerTime (δ : ℝ) (n bands lit k r v j : ℕ) :=
  max (((n:ℝ)+1)*((r:ℝ)+1))
    (charge δ (r+2*v+1) (3*n+1) v (online n bands) n j
      (supplyTime δ n bands lit k))

structure Approved (δ : ℝ) (solver : Book.Solver F) (C : ℕ) (x : Query F) (t : ℝ) : Prop where
  one : 1 ≤ t
  size : (x.1.1.2:ℝ) ≤ t
  screen : (x.2.width:ℝ) ≤ t
  grid : (x.2.screen.slots.1:ℝ) * (x.2.width+1:ℝ) ≤ t
  account : ∃ b, Admitted δ solver C (task x.1 x.2) b ∧ b ≤ t

set_option maxHeartbeats 1750000 in
theorem served [NeZero n] (r : Arrival n u d B D Γ U O k s H root)
    (pl : Placed h x) (e : 0 < δ) (g : Book.Double.Solves δ solver C) :
    let y := extractAll solver (x,d)
    (∃ b, Every (offers B D Γ U O) Set.univ (chosen n y) b ∧ vac (H.C b) ≠ 0) ∧
      Global (orderTag n u.1.2) (payline u 0) (chosen n y) ∧
      Approved δ solver C (x,d) (ledgerTime δ n h.k (shade n u).card k (tally s)
        (Fintype.card V) (chosen n y).card) := by
  choose m w O₀ sub ticket interval total using fun i =>
    NR53.Recovery.Mid.Fir.Fast.read r.wake pl (r.branches i) (by rw [r.zones];exact B.mem _)
  have a : Tickets h x w B Γ U O₀ := ticket
  have z := (enter_book r pl a δ).account (scope r pl a e) g e (fits r O₀)
  obtain ⟨v,proof,ok⟩ := z.1
  have v₀ : v ≠ 0 := fun p => ok (by rw [p,map_zero,map_zero])
  have j := r.closed.charges (t:=tally s) le_rfl
  have t : 1 ≤ (n+1:ℝ)*((tally s:ℝ)+1) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  refine ⟨⟨v,pick proof sub,ok⟩,rates r interval total proof v₀,
    t.trans (le_max_left _ _),?_,j.1.trans (le_max_left _ _),j.2.trans (le_max_left _ _),
    ⟨_,z.2,le_max_right _ _⟩⟩
  change (x.1.2:ℝ) ≤ _
  rw [pl.width]
  exact (r.closed.width ▸ j.1).trans (le_max_left _ _)

end NR53.Wedge.Spin.Deferred.Thaw.Fast

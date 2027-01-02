import NR15.Flag.RailDepart

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Rail
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {task : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}


open NR53.Phys.Uncut
variable {ι : Type*} {δ : ℝ}

variable {g₀ : ℕ}

variable {n₀ d₀ N₀ H₀ M₀ g₁ : ι → ℕ} {z₀ : ι → Shelf F} {V₀ U₀ : ι → Grid F}
    {D₀ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ}
    {u₀ : ι → Addr} {h₀ : ι → Mem F} {a₀ : ι → Mem ℕ} {y₀ : ι → Cabinet F}


variable {m₀ : ι → ℕ} {W₀ : ι → Forest.Request}

section
variable (e : 0 < δ)
    (v : ∀ i, Run (n₀ i) (d₀ i) (N₀ i) (H₀ i) (M₀ i) (g₁ i) (z₀ i)
      (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i)
      (W₀ i,(desk (z₀ i) (V₀ i) (d₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i)).launch) (m₀ i))
include v e

def total (δ : ℝ) (N H M : ℕ) := charge δ N H M + Consent.charge δ H N M

def arrival (n d H M : ℕ) (z : Shelf F) (V U : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (u : Addr) (h : Mem F) (a : Mem ℕ) (W : Forest.Request) (m : ℕ) :=
  let X := desk z V d D p₀ u h a
  let Z := (W,X.launch)
  (Stroke.proposal Z m,out n d H M z U D p₀ X.start (final Z m))

set_option maxHeartbeats 950000 in
theorem paced_move :
    Paced F (fun i => (pack (n₀ i) (d₀ i) (H₀ i) (M₀ i) (z₀ i)
        (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i),W₀ i,m₀ i))
      (fun i => arrival (n₀ i) (d₀ i) (H₀ i) (M₀ i) (z₀ i)
        (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i) (W₀ i) (m₀ i))
      (fun i => total δ (N₀ i) (H₀ i) (M₀ i)) (fun i => logFactor (N₀ i)) := by
  let _ : ∀ i, NeZero (n₀ i) := fun i => (v i).permit.allowed.choose
  let P := fun i => (pack (n₀ i) (d₀ i) (H₀ i) (M₀ i) (z₀ i)
        (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i),W₀ i,m₀ i)
  let X := fun i => desk (z₀ i) (V₀ i) (d₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i)
  let Z : ι → Branched.Job F := fun i => (W₀ i,(X i).launch)
  let T := fun i => total δ (N₀ i) (H₀ i) (M₀ i)
  have le (i) : charge δ (N₀ i) (H₀ i) (M₀ i) ≤ T i := by
    refine le_add_of_nonneg_right ?_
    unfold Consent.charge
    positivity
  have lt (i) : Stroke.invoice δ (Z i) (M₀ i) (m₀ i) ≤ T i :=
    ((v i).sized.invoice (v i).positive (by have := (v i).small;omega) (v i).cap e).trans
      (le_add_of_nonneg_left (zero_le_one.trans ((v i).permit.one e)))
  choose K root launch using fun i => (v i).started
  obtain ⟨Y,ride,h⟩ := Stroke.paid_ride launch e
  have r := ((paced_source e v).mono le).thenPaid (ride.mono lt)
  have p := Paced.input (F:=F) (a:=P) (T:=T) (Q:=fun i => logFactor (N₀ i))
  have q := p.fst.snd.fst.seq ((paced_thin e (fun i => (v i).permit)).mono le)
  have w := r.snd.fst.congr (d:=fun i => Uncut.thin (final (Z i) (m₀ i)))
    (fun i => (h i).metadata)
  exact r.fst.pair ((p.fst.pair (w.pair q)).thenPaid
    ((close_paid e (fun i => (v i).permit) U₀).mono le))

end
end NR15.Flag.Rail

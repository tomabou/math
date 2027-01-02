import NR15.Flag.RailClose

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


def Static (n d N H M g₀ : ℕ) (z : Shelf F) (V : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (u : Addr) (h : Mem F) (a : Mem ℕ) :=
  Admit n d N H M g₀ z V D p₀ u h a (desk z V d D p₀ u h a).start

def stationary (n d H M : ℕ) (z : Shelf F) (V U : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (u : Addr) (h : Mem F) (a : Mem ℕ) :=
  let x := (desk z V d D p₀ u h a).start
  out n d H M z U D p₀ x x

theorem Grant.static
    (g : Grant task s d N H M b t 0 z V U D p₀ u h a c f ρ π τ Q A₀ A) :
    Static n d N H M (finish b t 0) z V D p₀ u h a :=
  g.admit g.station.1

theorem paced_station (e : 0 < δ)
    (v : ∀ i, Static (n₀ i) (d₀ i) (N₀ i) (H₀ i) (M₀ i) (g₁ i) (z₀ i)
      (V₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i))
    (U₀ : ι → Grid F) :
    Paced F (fun i => pack (n₀ i) (d₀ i) (H₀ i) (M₀ i) (z₀ i)
        (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i))
      (fun i => stationary (n₀ i) (d₀ i) (H₀ i) (M₀ i) (z₀ i)
        (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i))
      (fun i => charge δ (N₀ i) (H₀ i) (M₀ i)) (fun i => logFactor (N₀ i)) := by
  let X := fun i => pack (n₀ i) (d₀ i) (H₀ i) (M₀ i) (z₀ i)
    (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i)
  have p := Paced.input (F:=F) (a:=X) (T:=fun i => charge δ (N₀ i) (H₀ i) (M₀ i))
    (Q:=fun i => logFactor (N₀ i))
  unfold Static at v
  have q := p.snd.fst.seq (paced_thin e v)
  exact (p.pair (q.pair q)).thenPaid (close_paid e v U₀)

end NR15.Flag.Rail

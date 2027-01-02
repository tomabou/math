import NR15.Flag.RailClose
import NR15.Flag.RailMove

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

set_option maxHeartbeats 820000 in
theorem paced_source :
    Paced F (fun i => (pack (n₀ i) (d₀ i) (H₀ i) (M₀ i) (z₀ i)
        (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i),W₀ i,m₀ i))
      (fun i =>
        let X := desk (z₀ i) (V₀ i) (d₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i)
        Stroke.source (W₀ i,X.launch) (assigned X (U₀ i)) (M₀ i) (m₀ i))
      (fun i => charge δ (N₀ i) (H₀ i) (M₀ i)) (fun i => logFactor (N₀ i)) := by
  let _ : ∀ i, NeZero (n₀ i) := fun i => (v i).permit.allowed.choose
  let X := fun i => ingress (z₀ i) (V₀ i) (d₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i)
  have y : Budget (fun i => charge δ (N₀ i) (H₀ i) (M₀ i)) := fun i => (v i).permit.one e
  have b := fill_paid (fun i => (X i,a₀ i)) (fun i => by
    change ((z₀ i).width:ℝ) ≤ _
    rw [(v i).permit.width]
    exact (Refit.cost e (v i).permit.allowed).2.2.2.trans ((v i).permit.funds e)) y
  have c := assigned_paid (fun i => (fill (X i) (a₀ i),U₀ i))
    (fun i => fill_good (v i).permit.good _)
  let P := fun i => (pack (n₀ i) (d₀ i) (H₀ i) (M₀ i) (z₀ i)
        (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i),W₀ i,m₀ i)
  have p := Paced.input (F:=F) (a:=P) (T:=fun i => charge δ (N₀ i) (H₀ i) (M₀ i))
    (Q:=fun i => logFactor (N₀ i))
  have q := p.fst.snd.fst.seq (paced_thin e (fun i => (v i).permit))
  have w := p.fst.snd.fst.thenPaid b
  have a := (w.pair p.fst.snd.snd.fst).thenPaid (c.mono (fun i => (v i).permit.open_fee e))
  have u := (q.fst.fst.fst.pair w.snd.fst.snd.snd).pair q.snd
  exact (p.snd.fst.pair u).pair (a.pair (p.fst.fst.snd.snd.pair p.snd.snd))

end
end NR15.Flag.Rail

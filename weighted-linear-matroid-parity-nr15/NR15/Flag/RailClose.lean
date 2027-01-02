import NR15.Flag.RailPack
import NR15.Flag.RailStation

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

section
variable (e : 0 < δ)
    (v : ∀ i, Admit (n₀ i) (d₀ i) (N₀ i) (H₀ i) (M₀ i) (g₁ i) (z₀ i)
      (V₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i) (y₀ i))
include v e

theorem paced_thin :
    Paced F (fun i => (ingress (z₀ i) (V₀ i) (d₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i),a₀ i))
      (fun i => Uncut.thin (desk (z₀ i) (V₀ i) (d₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i)).start)
      (fun i => charge δ (N₀ i) (H₀ i) (M₀ i)) (fun i => logFactor (N₀ i)) := by
  let _ : ∀ i, NeZero (n₀ i) := fun i => (v i).allowed.choose
  let X := fun i => ingress (z₀ i) (V₀ i) (d₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i)
  have y : Budget (fun i => charge δ (N₀ i) (H₀ i) (M₀ i)) := fun i => (v i).one e
  have b := fill_paid (fun i => (X i,a₀ i)) (fun i => by
    change ((z₀ i).width:ℝ) ≤ _
    rw [(v i).width]
    exact (Refit.cost e (v i).allowed).2.2.2.trans ((v i).funds e)) y
  have c := thin_desk (fun i => fill (X i) (a₀ i)) (fun i => fill_good (v i).good _)
  exact (b.paced _).seq ((c.cap (fun i => (v i).delay)).mono (fun i => (v i).open_fee e))

set_option maxHeartbeats 720000 in
theorem close_paid (U₀ : ι → Grid F) :
    Paid F (fun i => (pack (n₀ i) (d₀ i) (H₀ i) (M₀ i) (z₀ i)
      (V₀ i) (U₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i),Uncut.thin (y₀ i),
      Uncut.thin (desk (z₀ i) (V₀ i) (d₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i)).start))
      (fun i => out (n₀ i) (d₀ i) (H₀ i) (M₀ i) (z₀ i) (U₀ i) (D₀ i) (p₁ i)
        (desk (z₀ i) (V₀ i) (d₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i)).start (y₀ i))
      (fun i => charge δ (N₀ i) (H₀ i) (M₀ i)) := by
  let _ : ∀ i, NeZero (n₀ i) := fun i => (v i).allowed.choose
  let Y := Case F × Cabinet F × Cabinet F
  have k : Fixed F (fun x : Y =>
      let w := x.1.2.1.1.pack
      (x.1.1,((w.tape,w.2),x.1.2.2.1),x.2,w.tags,x.1.2.2.2)) := by circuit
  refine Paid.input.thenFixed k (fun i => (v i).one e) |>.seq ?_
  have r := Refit.paid_slab (z₀:=fun i =>
    Uncut.thin (desk (z₀ i) (V₀ i) (d₀ i) (D₀ i) (p₁ i) (u₀ i) (h₀ i) (a₀ i)).start)
    e (fun i => (v i).allowed) U₀ (fun i => (z₀ i).owner)
    (fun i => (z₀ i).cut)
  exact r.mono (fun i => (v i).funds e)

end
end NR15.Flag.Rail

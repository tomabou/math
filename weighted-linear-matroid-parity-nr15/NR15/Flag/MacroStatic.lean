import NR15.Flag.MacroOrder
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}

open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR15.Flag.Rail (desk Loaded thin_desk pack)
variable {ν : Fin n → Prop} {marks : Mem Bool} {lo L C : ℕ}
structure Recovered (e : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀)
    (d N H lo b t : ℕ)
    (z : Shelf F) (c : Upper (Fin n)) (f : Fin n → Fin n) (π : Fin n → ℤ)
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (A : Wedge.Form F (Fin n → F))
    (y : Cabinet F) (U' : Grid F)
    (ξ : Upper (Fin n)) (P : FamilyOut F (Fin n))
    (E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (G : Wedge.Form F (Fin n → F))
    (ζ : Upper (Fin n)) (P₁ : FamilyOut F (Fin n))
    (E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (q : Fin n → ℤ) (P₂ : FamilyOut F (Fin n))
    (E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (G₁ : Wedge.Form F (Fin n → F)) : Prop where
  docket : Lobby.Docket ((Branched.layout e).restrict s) c (completed f e)
    (localPeer ((Branched.layout e).restrict s) c) π (signs (rowBits n d)) d y
    z.board.2.2 z.owner z.cut (topForm A A₀) ξ P E G ζ P₁ E₁ q P₂ E₂ G₁
  identity : effective c.zone (completed f e) = f
  ok : Shelf.Ok (Rail.next n d z y) ζ f (completed f e) (actual n y) q (rowBits n d) P₂ E₂ G₁
  stored : Pivot.Stored n ζ (actual n y) (rowBits n d) (report n d y).1
    (report n d y).2.1 (report n d y).2.2 (Retie.lit n d)
  sorted : NR15.Canopy.Sorted n (report n d y).1
  grid : NR15.Root.Match.Lined (rowBits n d)
    (Slice.lowTable (report n d y).1 (Retie.lit n d) N H lo (topForm G₁ E₂)) U'
  tally : WideDepth n (report n d y).1 N H b d t
  count : (report n d y).1.1 ≤ 10*n
  runs : (report n d y).2.1.1 ≤ 4*d+2
  source : Observed.Source n d y

  deep : Deep (big (Slice.sort N H lo) (rowBits n d)) ζ
  unit : axisChange (localPeer ((Branched.layout e).restrict s) c)
    (Observed.stack n y).2.1 = 1

structure Static (n d N H M lo C g₀ : ℕ) (ν : Fin n → Prop) (marks : Mem Bool)
    (z : Shelf F) (V : Grid F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (u : Addr) (h : Mem F) (a : Mem ℕ) : Prop where
  pos : NeZero n
  scatter : Refit.Scatter n d N H M g₀ (desk z V d D p₀ u h a).start
  pre : Tidy.Order n N H lo M C z.old D p₀ (Retie.lit n d) ν marks
  post :
    let l := report n d (desk z V d D p₀ u h a).start
    Tidy.Order n N H lo M C l.1 l.2.1 l.2.2 (Retie.lit n d) ν marks
  good : (ingress z V d D p₀ u h).pack.Good
  width : z.width = n
  delay : (ingress z V d D p₀ u h).delay ≤ logFactor N
  cost : (ingress z V d D p₀ u h).total ≤ 2*Refit.setup N H

def charge (δ : ℝ) (N H M C : ℕ) :=
  2*Refit.setup N H + Refit.bill δ N H M + Tidy.bill δ N H M C

abbrev Case (F : Type) := Rail.Case F × ℕ × ℕ × Mem Bool
def input (n d N H M lo : ℕ) (marks : Mem Bool)
    (z : Shelf F) (V U : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (u : Addr) (h : Mem F) (a : Mem ℕ) : Case F :=
  (pack n d H M z V U D p₀ u h a,N,lo,marks)

def stationary (n d N H lo : ℕ) (marks : Mem Bool)
    (z : Shelf F) (V U : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (u : Addr) (h : Mem F) (a : Mem ℕ) : Refit.Return F :=
  let x := (desk z V d D p₀ u h a).start
  (Pivot.wheel (Rail.next n d z x) (sweep n d N H lo marks z U D p₀ x)
    (report n d x).2.1 (report n d x).2.2,(Observed.stack n x).2.1)

end NR15.Flag.Macro

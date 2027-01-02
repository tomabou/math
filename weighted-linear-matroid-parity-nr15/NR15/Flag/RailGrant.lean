import NR15.Flag.LobbyTurn
import NR15.Flag.RefitSlabPaid
import NR15.Flag.GlassStay
import NR15.Flag.RefitSparse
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
    {S S₀ : Selection r} {s : S ⊆ S₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}

def desk (z : Shelf F) (V : Grid F) (d : ℕ) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (u : Addr) (h : Mem F) (a : Mem ℕ) :=
  Glass.fill (Glass.ingress z V d D p₀ u h) a

def cargo (z : Shelf F) (D : Postorder.Split.Table) (p₀ : Mem ℕ) :=
  Refit.bare z.old D p₀

structure Scale (n d p N H M b t T : ℕ) : Prop where
  cap : d ≤ n
  room : 13*(n+1) ≤ N
  wide : 2*(n+H*H) ≤ N
  rank : 28*d+5 ≤ H*H
  large : 14 ≤ H
  positive : 1 ≤ M
  small : 4*M ≤ H
  time : T ≤ M*M
  height : 2*(M*M) ≤ H → 4*(b+1)+5+(t+(5*T+4)) ≤ H
  labels : n ≤ 4*(2*d+1+p+1)
  names : p ≤ n

structure Grant (e : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀)
    (d N H M b t T : ℕ)
    (z : Shelf F) (V U : Grid F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (u : Addr) (h : Mem F) (a : Mem ℕ)
    (c : Upper (Fin n)) (f ρ : Fin n → Fin n) (π τ : Fin n → ℤ)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Wedge.Form F (Fin n → F)) : Prop where
  ok : Shelf.Ok z c f ρ π τ (rowBits n d) Q A₀ A
  seen : Shelf.Seen z V c f ρ π τ (rowBits n d) Q A₀ A
  stored : Pivot.Stored n c π (rowBits n d) z.old D p₀ z.board.2.1
  grid : NR15.Root.Match.Lined (rowBits n d) (Slice.fullTable z.old (topForm A A₀)) U
  access : Glass.Access c u h a e π τ (rowBits n d) A
  space : Space ((Branched.layout e).restrict s) c
  margin : Margin c z.old T
  count : z.old.1 ≤ 10*n
  runs : D.1 ≤ H*H
  tally : Slice.Depth n z.old (Weave.marked N H b (rowBits n d) z.old) t
  earlier : EarlierBelow n z.old (fun _ => False) (2*(M*M)+3)
  scale : Scale n d p N H M b t T

abbrev Loaded (e : Reprice.Task (Ordinary.Name p S₀) n)
    (z : Shelf F) (V U : Grid F) (d : ℕ) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (u : Addr) (h : Mem F) (a : Mem ℕ)
    (c : Upper (Fin n)) (f : Fin n → Fin n) (π τ : Fin n → ℤ)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Wedge.Form F (Fin n → F)) (j : Fin n → Fin n) (Y : Fin n → FamilyOut F (Fin n)) :=
  Glass.Open (desk z V d D p₀ u h a) U e c (completed f e) π τ Q A₀ A
    (Slice.fullTable z.old (topForm A A₀)) j Y

end NR15.Flag.Rail

import NR15.Flag.LowDocket
import NR15.Root.MdSweepPay
import NR15.Root.MdTray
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

def Preferred (n : ℕ) (κ : Replace.Packet F) (Z : Set (Fin n)) (π : Fin n → ℤ) :=
  ∀ w : Refill.File F, w.tape = κ → (∀ i ∈ Z, w.table.2 i.val = π i) → Restitch.Priority w n

structure Scale (n d p N H M lo b t : ℕ) : Prop where
  cap : d ≤ n
  room : 13*(n+1) ≤ N
  wide : 2*(n+H*H) ≤ N
  rank : 28*d+5 ≤ H*H
  base : 4*lo+14 ≤ H
  positive : 1 ≤ M
  small : M ≤ H
  width : b+1 ≤ H
  time : t ≤ M*M
  height : 2*(M*M) ≤ H → 4*(b+1)+5+t ≤ H
  labels : n ≤ 4*(2*d+1+p+1)
  names : p ≤ n

/-- At final release none of the later budget uses an uncompressed height.
The second alternative covers this case with the full squared radius. -/
def WideDepth (n : ℕ) [NeZero n] (κ : Replace.Packet F) (N H b d t : ℕ) :=
  Slice.Depth n κ (Weave.marked N H b (rowBits n d) κ) t ∨
    (H*H ≤ t ∧ 100*Fintype.card {i // rowBits n d i = true}+10 ≤ H*H)

theorem WideDepth.part {κ : Replace.Packet F} (w : WideDepth n κ N H b d t)
    (a : t < H*H) : Slice.Depth n κ (Weave.marked N H b (rowBits n d) κ) t :=
  w.resolve_right (fun h => a.not_ge h.1)

theorem WideDepth.relax {κ : Replace.Packet F} (w : WideDepth n κ N H b d t) (h : t ≤ M*M)
    (e : D.1+1 ≤ H*H) : Slice.Relaxed n κ (rowBits n d) D (Weave.marked N H b (rowBits n d) κ) (M*M) :=
  w.imp (fun z i => (z i).trans h) (fun z => ⟨z.2.trans (z.1.trans h),e.trans (z.1.trans h)⟩)

structure Grant (e : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀)
    (d N H M lo b t L C : ℕ) (ν : Fin n → Prop) (marks : Mem Bool)
    (z : Shelf F) (V U : Grid F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (u : Addr) (h : Mem F) (a : Mem ℕ)
    (c : Upper (Fin n)) (f ρ : Fin n → Fin n) (π τ : Fin n → ℤ)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Wedge.Form F (Fin n → F)) : Prop where
  ok : Shelf.Ok z c f ρ π τ (rowBits n d) Q A₀ A
  seen : Shelf.Seen z V c f ρ π τ (rowBits n d) Q A₀ A
  strong : Weave.Strong c
  pair : Refill.Partners c.zone
  short : Matching.Loose (rowBits n d) z.old (Retie.lit n d) N H lo
  bound : Needles.Bound n (rowBits n d) z.old D p₀
  close : Needles.Nearby (rowBits n d) z.old D
  preferred : Preferred n z.old c.zone π
  rules : Matching.Rules n N H lo z.old (Retie.lit n d) π ν
  grid : NR15.Root.Match.Lined (rowBits n d) (Slice.lowTable z.old (Retie.lit n d) N H lo (topForm A A₀)) U
  access : Glass.Access c u h a e π τ (rowBits n d) A
  space : Space ((Branched.layout e).restrict s) c
  margin : Margin c z.old 0
  count : z.old.1 ≤ 10*n
  runs : Compact.Size (Retie.lit n d) n + D.1 + 1 ≤ H*H
  tally : WideDepth n z.old N H b d t
  deep : Deep (big (Slice.sort N H lo) (rowBits n d)) c
  tracked : ∀ i : Fin n, marks i.val = true ↔ ν i
  ticket : Tidy.LowInvoice n z.old ν L N H lo (Retie.lit n d)
  fee : (4*lo+14)*L ≤ H*C
  scale : Scale n d p N H M lo b t

end NR15.Flag.Macro


import NR15.Flag.MacroGrant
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

open NR15.Root.Slice
variable {κ : Replace.Packet F}

theorem Scale.order (g : Scale n d p N H M lo b t)
    (raw : Raw n (rowBits n d) κ D p₀) (near : Needles.Nearby (rowBits n d) κ D)
    (count : κ.1 ≤ 10*n) (runs : Compact.Size (Retie.lit n d) n + D.1 + 1 ≤ H*H)
    (tally : WideDepth n κ N H b d t)
    (old : Upper.Kept (orderTag n κ).Known true 0 c ρ π τ (signs (rowBits n d)) Q A₀)
    (size : κ.1 = c.nodes) (ripe : Ripe c)
    (deep : Deep (big (sort N H lo) (rowBits n d)) c)
    (tracked : ∀ i : Fin n, marks i.val = true ↔ ν i)
    (ticket : Tidy.LowInvoice n κ ν L N H lo (Retie.lit n d))
    (fee : (4*lo+14)*L ≤ H*C) :
    Tidy.Order n N H lo M C κ D p₀ (Retie.lit n d) ν marks := by
  have h : 2 ≤ H := by have := g.base;omega
  have a : κ.1 ≤ N := by have := g.room;omega
  have u : Slice.Layout n N H (b+1) M κ D p₀ (Retie.lit n d) := by
    refine ⟨?_,g.wide,runs,a,h,g.positive,g.small,g.width,Weave.unmarked_relaxed ?_⟩
    · change Raw n (Bands.colors n (Retie.lit n d)) κ D p₀
      rwa [Retie.lit_bits]
    rw [Retie.lit_bits]
    exact tally.relax g.time (by omega)
  refine Tidy.arrange_low (s:=L)
    ⟨{ u with bottom := le_rfl, depth := u.depth.mono (fun k _ => u.both k) },
      ?_,g.base,?_⟩ tracked ticket fee
  · rwa [Retie.lit_bits]
  rw [Retie.lit_bits]
  exact ⟨c,ρ,π,τ,Q,A₀,old,size,ripe,deep⟩

def sweep (n d N H lo : ℕ) (marks : Mem Bool) (z : Shelf F) (U : Grid F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (x : Cabinet F) :=
  Tidy.sweep n N H lo (report n d x).1 (report n d x).2.1 (report n d x).2.2
    (Retie.lit n d) marks false
    (Tidy.sweep n N H lo z.old D p₀ (Retie.lit n d) marks true U)

theorem grid {K J : Matrix (Fin n) (Fin n) F}
    (left : Tidy.Order n N H lo M C z.old D p₀ (Retie.lit n d) ν marks)
    (right : Tidy.Order n N H lo M C (report n d x).1 (report n d x).2.1 (report n d x).2.2
      (Retie.lit n d) ν marks)
    (input : NR15.Root.Match.Lined (rowBits n d) (lowTable z.old (Retie.lit n d) N H lo K) U)
    (same : Tidy.backed z.old (Retie.lit n d) N H lo ν K =
      Tidy.backed (report n d x).1 (Retie.lit n d) N H lo ν J) :
    NR15.Root.Match.Lined (rowBits n d) (lowTable (report n d x).1 (Retie.lit n d) N H lo J)
      (sweep n d N H lo marks z U D p₀ x) := by
  rw [← Retie.lit_bits] at input ⊢
  have v := left.lifted input
  rw [same] at v
  exact right.lowered v

end NR15.Flag.Macro


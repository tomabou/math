import NR15.Flag.RailGrant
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

variable {z' : Shelf F} {U' : Grid F} {D' : Postorder.Split.Table} {p' : Mem ℕ}

abbrev next (n d : ℕ) (z : Shelf F) (y : Cabinet F) :=
  sheets n d y z.board.2.2 z.owner z.cut

def revised (n d H M : ℕ) (z : Shelf F) (U : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (x y : Cabinet F) :=
  Refit.alter n d H M (cargo z D p₀) y x U

abbrev out (n d H M : ℕ) (z : Shelf F) (U : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (x y : Cabinet F) : Refit.Return F :=
  (Pivot.wheel (next n d z y) (revised n d H M z U D p₀ x y)
    (report n d y).2.1 (report n d y).2.2,(Observed.stack n y).2.1)

structure Recovered (e : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀)
    (d N H b t : ℕ)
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
  ok : Shelf.Ok (next n d z y) ζ f (completed f e) (actual n y) q (rowBits n d) P₂ E₂ G₁
  stored : Pivot.Stored n ζ (actual n y) (rowBits n d) (report n d y).1
    (report n d y).2.1 (report n d y).2.2 (Retie.lit n d)
  sorted : NR15.Canopy.Sorted n (report n d y).1
  grid : NR15.Root.Match.Lined (rowBits n d)
    (Slice.fullTable (report n d y).1 (topForm G₁ E₂)) U'
  tally : Slice.Depth n (report n d y).1
    (Weave.marked N H b (rowBits n d) (report n d y).1) t
  count : (report n d y).1.1 ≤ 10*n
  runs : (report n d y).2.1.1 ≤ 4*d+2
  source : Observed.Source n d y

def finish (b t T : ℕ) := 4*(b+1)+5+(t+(5*T+4))

theorem longer (v : Prefixes.Pass n T x y) (l : T ≤ t) : Prefixes.Pass n t x y := by
  intro i
  obtain ⟨a,b,w⟩ := v i
  exact ⟨a,b.trans (Int.ofNat_le.mpr l),w⟩

end NR15.Flag.Rail

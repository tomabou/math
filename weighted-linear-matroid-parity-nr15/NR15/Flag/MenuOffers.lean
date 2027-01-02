import NR15.Flag.MenuPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


def first (P : Page F) : Lace.Recipe F := (select P false false true,P.2)

structure Offers (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (B : Node F N) (e : Stroke F N) (P : Page F) : Prop where
  links : ∀ b c f i a, e.links i a → Beam.want s c a →
    (f = true ∨ a ∉ B.chart.dom) →
    i ∈ Tile.names (select P b c f) ∧ P.2 i = Lace.relayAt F (uid a)
  pairs : ∀ f i item a b l r, e.pair i item a b l r →
    i ∈ Tile.names (select P false false f) ∧ P.2 i = item
  origin : ∀ b c f i, i ∈ Tile.names (select P b c f) →
    (∃ a, e.links i a ∧ (f = true ∨ a ∉ B.chart.dom)) ∨
    b = false ∧ c = false ∧ ∃ item a b l r, e.pair i item a b l r

theorem Offers.subset (w : Offers s uid B e P)
    (u : i ∈ Tile.names (select P back c (decide (j=0)))) :
    i ∈ Tile.names (first P).1 := by
  rcases w.origin _ _ _ _ u with ⟨a,r,_⟩|⟨_,_,y,a,b,l,r,d⟩
  · exact (w.links _ _ _ _ _ r (.inl rfl) (.inl rfl)).1
  exact (w.pairs _ _ _ _ _ _ _ d).1

structure Presents (s : Fin N → ℤ) (uid : Fin N → ℕ) (n : ℕ) (A : ℕ → Node F N)
    (D : ℕ → Stroke F N) (W : Mem (Page F)) : Prop where
  single : ∀ t < n, Offers s uid (A t) (D t) (W t)
  unique : ∀ t < n, ∀ k < n, ∀ i, i ∈ Tile.names (first (W t)).1 →
    i ∈ Tile.names (first (W k)).1 → k=t

structure Requests (W : Mem (Page F)) (o : ℕ) (x : Lace.Source F) (z : Script F) : Prop where
  atTime : ∀ t < z.1.1, z.1.2 t = W (o+t)
  len : z.1.1 = Sluice.depth x.1.1
  run : z.2.1 = Sluice.back x.1.1
  col : z.2.2 = x.1.2.1
  list : x.2 = recipe z

variable (r₀ : Requests W o x z)
include r₀

theorem Requests.page (w : j < z.1.1) :
    names z j = select (W (o+j)) (Sluice.back x.1.1) x.1.2.1 (decide (j=0)) := by
  rw [names,r₀.atTime j w,r₀.col,r₀.run]

theorem Requests.range (h : o + Sluice.depth x.1.1 ≤ n)
    (w : j < z.1.1) : o+j<n := by
  rw [r₀.len] at w
  omega

end NR15.Flag.Aux.Station.Menu


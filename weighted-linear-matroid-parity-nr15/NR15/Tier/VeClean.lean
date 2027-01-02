import NR15.Tier.FoldMount
import NR15.Tier.WireBridge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

open NR53.Branched
variable {K : Grid F} {a₀ : Mem ℕ}


open Wire.Reader (clean piles_same)
variable [Fintype U]

theorem polished (b : Stacked R x P) :
    Stacked R (clean x) P :=
  ⟨b.root,b.clean,fun k =>
    (b.saved k).move (fun _ _ => rfl) (fun i _ => piles_same b.root.data.length i)⟩

theorem processed (l : Level.width x = n)
    (y : Drain.Data B τ f₀ pay R (evalAt n x.1.1.1.2)
      (Front.paint n x.1.1) (piles n x) P T) :
    Drain.Data B τ f₀ pay R (evalAt n (clean x).1.1.1.2)
      (Front.paint n (clean x).1.1) (piles n (clean x)) P T := by
  obtain ⟨v,q⟩ := y.visible
  refine ⟨⟨v,q.fixed,fun j b =>
    (q.trees j b).change (fun i _ => .inr (piles_same l i)) (fun _ _ => rfl),
    q.cross⟩,y.clean,fun k =>
    (y.saved k).move (fun _ _ => rfl) (fun i _ => piles_same l i),
    fun i => (y.depth i).same (piles_same l i),y.odd,y.unique,y.real,?_⟩
  intro j
  have a : startPrices (piles n (clean x)) (Wedge.home R) (evalAt n (clean x).1.1.1.2) =
      startPrices (piles n x) (Wedge.home R) (evalAt n x.1.1.1.2) :=
    funext fun i => (original_eq i _ _ (piles_same l i)).symm
  dsimp only
  rw [a]
  exact y.fee _

theorem clean_full (p : Level.Sound n (clean x)) (b : Stacked R x P)
    (y : Drain.Data B τ f₀ pay R (evalAt n x.1.1.1.2)
      (Front.paint n x.1.1) (piles n x) P T)
    (v : Window.Displays n (Branched.close x a₀) K)
    (g : Sums n x) : Full n (clean x) (survey (clean x) K) := by
  have l : Level.width x = n := p.dim
  obtain ⟨A,ρ,C,M,w,e⟩ := v
  change Uncut A ρ (piles n x) (currentPin n x) (entries n x) C M at w
  obtain ⟨i,j⟩ := Phys.printed (z:=x) b.root.data
  rw [i,j] at w
  have z : Uncut A ρ (piles n (clean x)) (Wedge.home R) D.B C M :=
    ⟨⟨w.chart.fixed,fun j b =>
      (w.chart.trees j b).change (fun i _ => .inr (piles_same l i)) (fun _ _ => rfl),
      w.chart.cross⟩,w.inject,w.all⟩
  exact full p e (initial p (polished b) (processed l y) z) (Wire.Reader.cache l g)

end Wave
end NR15.Tier.Fold

import NR15.Survey.Areas

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}


open NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Repair NR15.Ridge
variable {z : Cabinet F} {D : Tableau F} {u : ℕ → ℕ} {scale : Mouth.Scale}
  {L : List (Stroke F n)} {Z : List (Fin n)} {E : Finset ℕ}


theorem Extracted.inject (h : Extracted n f g u) (a : k < V) (b : l < V) (e : u k = u l) :
    k = l := by
  rcases lt_trichotomy k l with d|d|d
  · exact False.elim ((h.order _ _ d b).ne e)
  · exact d
  exact False.elim ((h.order _ _ d a).ne e.symm)

def place (f : Replace.Packet F) (u : ℕ → ℕ) (i : Fin n) (k : ℕ) := above f i f.1 (u k)

theorem Extracted.located (h : Extracted n f g u)
    (a : k < V) (v : i ∈ Q k) : i ∈ P (u k) := by rw [h.same _ a]; exact v

theorem Extracted.positions (h : Extracted n f g u)
    (e : E ⊆ parts g (extant g μ cap) i) : Set.InjOn (place f u i) ↑E := by
  intro k z l w e₀
  obtain ⟨d,_,p⟩ := part (e z)
  obtain ⟨c,_,q⟩ := part (e w)
  have m := h.located d p
  have a := h.located c q
  have := up m (h.bound _ d)
  have := up a (h.bound _ c)
  unfold place at e₀
  exact h.inject d c (unique m a (by omega))

theorem Extracted.range_bound (h : Extracted n f g u) (v : Registry n x f)
    (e : k ∈ parts g (extant g μ cap) i) (b : cap i ≤ count g i k)
    (p : cap i = low (deck n x) i L) :
    place f u i k < Avenue.future (deck n x) L i := by
  obtain ⟨d,_,m⟩ := part e
  have w := up (h.located d m) (h.bound _ d)
  have a : count f i U = Ridge.high (Ridge.deck n x) i := v.height _
  have := h.depth i d
  rw [place,Avenue.future]
  omega

theorem Extracted.score (h : Extracted n f g u) (v : Registry n x f) (w : Level.Sound n x)
    (e : k ∈ parts g (extant g μ cap) i) (c : ∀ i ∈ Z, μ i) (scale : Mouth.Scale) :
    Volume.creditAt scale (Q k) =
      Volume.reduced scale Z (Ridge.point (deck n x) i (place f u i k)) := by
  obtain ⟨d,⟨_,j⟩,m⟩ := part e
  dsimp only [Volume.reduced,Ridge.point,place]
  rw [← v.area w (h.bound _ d) (h.located d m),h.same _ d]
  refine (ite_eq_right ?_).symm
  rintro ⟨l,b,a⟩
  exact j ⟨l,a,c l b⟩


end NR15.Root.High.Logbook

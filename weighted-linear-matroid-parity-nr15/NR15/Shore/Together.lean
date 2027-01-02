import NR15.Shore.Depth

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

open NR15.Ridge
variable {L : List (Stroke F n)} {X Y : Deck F n}
local notation "A₀" => Ridge.deck n x
local notation "A₁" => Ridge.deck n y

variable (c : Registry n x f) (v : Registry n y g)
  (h : Level.Sound n x) (w : Level.Sound n y) (a₀ : Ridge.Trail (Ridge.deck n x) (Ridge.deck n y) L)
  (s₀ : ∀ r ∈ L, Ridge.Stable r)

include c h a₀ in
theorem even_low (b₀ : k < U) (m : i ∈ P k) (m' : j ∈ P k)
    (z : count f i k + (a+1) ≤ Ridge.low A₁ i L) :
    count f j k + (a+1) ≤ Ridge.low A₁ j L := by
  have e : count f i k + 1 + above f i U k = Ridge.high A₀ i := (up m b₀).trans (c.height i)
  have e' : count f j k + 1 + above f i U k = Ridge.high A₀ j := by
    rw [rank₂ c.marked le_rfl b₀ m m'];exact (up m' b₀).trans (c.height j)
  have u := a₀.shift i
  have u' := a₀.shift j
  have q := (offsets a₀ (i:=i) (d:=above f i U k) (by omega)
    (by omega) (j:=j) (c.area h b₀ m ▸ m')).1
  omega

include c v h w a₀ s₀ in
set_option maxHeartbeats 800000 in
theorem pair_low (b₀ : k < U) (m : i ∈ P k)
    (z : count f i k + 2 ≤ Ridge.low A₁ i L) :
    ∃ l, Coupled n f g k l := by
  let t := above f i U k
  have u : count f i k + 1 + t = Ridge.high A₀ i := (up m b₀).trans (c.height i)
  have z₀ := a₀.shift i
  have z₁ := a₀.last i
  let t' := Ridge.high A₁ i - (count f i k + 1)
  have s : Ridge.width A₀ A₁ L i < t := by omega
  have e : Ridge.high A₀ i + t' = Ridge.high A₁ i + t := by unfold t';omega
  have z'₀ : 0 < t' := by unfold t';omega
  have u' : t' < Ridge.high A₁ i := by omega
  obtain ⟨l,b₁,m',z'⟩ := v.row i u'
  obtain ⟨_,p,_⟩ := a₀.survivor s₀ s.le (by omega) e
  have b : P k = Q l := by
    rw [c.area h b₀ m,v.area w b₁ m',z'];exact congrArg Prod.snd p
  have y₀ (j₀ : Fin n) (o : j₀ ∈ P k) :
      count f j₀ k = count g j₀ l ∧ item f k j₀.val = item g l j₀.val := by
    have o' : j₀ ∈ Q l := b ▸ o
    have l₀ : above f j₀ U k = t := rank₂ c.marked le_rfl b₀ o m
    have l₁ : above g j₀ V l = t' := (rank₂ v.marked le_rfl b₁ o' m').trans z'
    have y₁ : count f j₀ k + 1 + t = Ridge.high A₀ j₀ := by
      rw [←l₀,up o b₀,c.height];rfl
    have y₂ : count g j₀ l + 1 + t' = Ridge.high A₁ j₀ := by
      rw [←l₁,up o' b₁,v.height];rfl

    obtain ⟨g₀,g₁⟩ := offsets a₀ s.le (by omega) (j:=j₀) (c.area h b₀ m ▸ o)
    have e₁ : Ridge.high A₀ j₀ + t' = Ridge.high A₁ j₀ + t := by omega
    have u₀ : t < Ridge.high A₀ j₀ := by omega
    obtain ⟨_,p₀,q₀⟩ := a₀.survivor s₀ (by omega) u₀ e₁
    have e₂ : Ridge.high A₀ j₀ + (t'-1) = Ridge.high A₁ j₀ + (t-1) := by omega
    have q₁ := (a₀.survivor s₀ (by omega) (by omega) e₂).2.2
    refine ⟨by omega,Prod.ext ?_ ?_⟩
    · change (f.2.1.2 k).1 = (g.2.1.2 l).1
      rw [c.index h b₀ o,v.index w b₁ o',l₀,l₁]
      exact congrArg Fin.val (congrArg Prod.fst p₀)
    rw [c.data b₀ o,v.data b₁ o',l₀,l₁]
    refine Prod.ext ?_ (congrArg (fun a => a.2.2.1) q₀)
    change duration _ t = duration _ t'
    rw [← Nat.sub_add_cancel (show 1 ≤ t by omega),← Nat.sub_add_cancel z'₀,duration,duration]
    exact congrArg Prod.fst q₁
  exact ⟨l,b₀,b₁,b,fun i u => (y₀ i u).1,fun i u => (y₀ i u).2⟩



end NR15.Root.High.Logbook

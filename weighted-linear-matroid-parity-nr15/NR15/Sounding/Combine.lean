import NR15.Shore.Twist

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

open NR53.Phys.Reader NR53.Repair.Actual.Forest
variable [NeZero n] {z : Cabinet F} {D : Tableau F} {r₀ p₀ h₀ : ℕ}
  {J : Selection p₀} {S : Selection r₀} {T : Mat F r₀ p₀}
  {τ : Reprice.Task (Ordinary.Name p₀ S) n} {c : Fin p₀ → ℤ}
  {L : Prices r₀ h₀} {l₀ : Ordinary.Answer} {v : Addr}


open NR53.Wedge.Spin.Fold NR53.Branched.Reduce.Peel NR53.Repair
variable {mp : Mem (ℕ × F × F)} {μ₀ : Fin n → Fin n} {xs : List (Slip F (Fin n))}
  {Z : Matrix (Fin n) (Fin n) F}


open NR53.Skew NR53.Phys.Reader.Collect
variable {G E R K : Matrix (Fin n) (Fin n) F}
  {M W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {a₀ : Layout p₀ S n} {X₁ : Reprice.Task (Ordinary.Name p₀ S) n}


theorem cascade (b : BasisMove a₀ G) (w : BasisMove a₀ E) : BasisMove a₀ (G * E) := by
  refine ⟨b.unit.mul w.unit,?_⟩
  intro i j d
  obtain ⟨k,c,m⟩ := Repair.mul_trace d
  rcases b.group i k c with rfl|⟨l,h,g,q,t⟩
  · exact w.group _ _ m
  rcases w.group k j m with rfl|⟨l',h',g',q',t'⟩
  · exact Or.inr ⟨l,h,g,q,t⟩
  have a : l = l' := congrArg Prod.fst (a₀.pair (t.symm.trans q'))
  subst l'
  exact Or.inr ⟨l,h,g',q,t'⟩

theorem pairs_only (u : Good (Gauge.peer τ) (totalMix (Gauge.peer τ) xs) mp)
    (v : Good (Branched.layout τ).peer (totalMix (Branched.layout τ).peer xs) mp)
    (b : IsUnit (Gauge.axesMap τ mp)) :
    BasisMove (Branched.layout τ) (Gauge.axesMap τ mp) := by
  refine ⟨b,?_⟩
  intro i j h
  by_cases s : i = j
  · exact Or.inl s
  have y : (mp i.val).2.2 ≠ 0 := by
    intro z
    simp [Gauge.axesMap,Gauge.byPair,Skew.axis,Pi.single_apply,s,Ne.symm s,z] at h
  have p : Gauge.peer τ i = j := by
    by_contra p
    simp [Gauge.axesMap,Gauge.byPair,Skew.axis,Pi.single_apply,s,Ne.symm s,p,Ne.symm p] at h
  have r : (Branched.layout τ).peer i = j :=
    (Fin.ext (((v i).2.resolve_left y).symm.trans ((u i).2.resolve_left y))).trans p
  by_cases a : i ∈ Set.range (Branched.layout τ).leg
  · obtain ⟨⟨k,c⟩,rfl⟩ := a
    rw [Layout.peer_leg] at r
    exact Or.inr ⟨k,c,_,rfl,r.symm⟩
  exact False.elim (s ((Layout.peer_other a).symm.trans r))


end NR15.Root.High.Logbook

import NR15.Tier.IaLight
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open Phys Phys.Reader Phys.Reader.Collect Branched Rescan.Period
open Actual.Forest NR15 NR15.Root NR15.Flag NR15.Flag.RT
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {κ κ' η : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
    {χ : Fin n → Bool} {p q s π π' : Fin n → ℤ} {r : Bool}
    {α β : Spin.Structure (Fin n)} {γ ζ : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {A₀ A₁ B₀ C₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {root : Fin n → Fin n} {X Y Δ : Set (Fin n)} {fees : Mem ℤ}
    {rel : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop}
    {K H₀ : Form F (Fin n → F)} {σ : Session F (Fin n)}
    {J : Matrix (Fin n) (Fin n) F}

open Actual.Middle.Veil.Prefixes
variable {τ : Fin n → ℤ} {ρ : Fin n → Fin n}



open Finset Front NR15.Watch NR15.Tier.Track
variable {w : Set (Fin n) → Bool → Prop} {z y : Cabinet F} {h : Pile F} {t₀ T : ℕ}


namespace Light

variable {t₂ : ℤ}


theorem drift_short {g : Pile F}
    (m : Drift l h g) (x : Watch.Tick g k t₂) (r : t₂ < Repair.length h ∨ k < g.2.1) :
    Watch.Tick h k t₂ := by
  have e := x.range
  have b := x.lo
  have t := x.hi
  have q : k ≤ h.2.1 := by
    by_contra! a
    have s := (Watch.bounds m).1
    have eq : k = h.2.1 + 1 := by omega
    rw [eq,← Watch.next_eq m le_rfl (by omega),Watch.roof,ite_eq_left rfl] at b
    omega
  have v : Watch.Save h g k := ⟨e,fun j d => by unfold core;rw [m.saved q _ d]⟩
  refine ⟨x.base,q,by rwa [v.level],?_⟩
  rcases lt_or_eq_of_le e with u|u
  · rw [Watch.roof,ite_eq_right u.ne,← Watch.next_eq m q u] at t
    exact t
  have e₀ := r.resolve_right u.not_lt
  rw [Watch.roof,ite_eq_left u] at t
  by_cases d : k = h.2.1
  · rwa [Watch.roof,ite_eq_left d]
  rw [Watch.roof,ite_eq_right d]
  cases m with
  | resize => exact (d u).elim
  | push =>
    change k = h.2.1+1 at u
    omega
  | pop p a =>
    change k = h.2.1-1 at u
    have f := Repair.length_pop (h:=h) p
    have g : Repair.length h = h.1 + bottom h h.2.1 := rfl
    rw [show k+1 = h.2.1 by omega]
    omega

theorem drift_older (v : Watch.Flow z y n) (u : Watch.Flow y z n)
    (m : Drift l (piles n z i) (piles n y i))
    (x : Watch.Tick (piles n y i) k t₀) (h : mask y χ w i k)
    (r : t₀ < Repair.length (piles n z i) ∨ k < depthOf y i) :
    t₀ ∈ times z χ w i := by
  have g := drift_short m x (r.imp_left Int.ofNat_lt.mpr)
  have q : support z i k = support y i k :=
    Set.ext fun _ => ⟨fun ⟨l,a,m⟩ => ⟨l,a,v.forward m x.range⟩,
      fun ⟨l,a,m⟩ => ⟨l,a,u.forward m g.range⟩⟩
  exact mem_times.mpr ⟨k,g,by rwa [mask,q,v.base i _ g.range x.range]⟩

theorem drift_front (v : Watch.Flow z y n) (u : Watch.Flow y z n)
    (m : Drift l (piles n z i) (piles n y i))
    (t : amountAt z χ w i < amountAt y χ w i) :
    Repair.length (piles n z i) < Repair.length (piles n y i) ∧
    mask y χ w i (depthOf y i) := by
  have q : ¬times y χ w i ⊆ times z χ w i := fun x => t.not_ge (card_le_card x)
  obtain ⟨o,h,b⟩ := Finset.not_subset.mp q
  have p := time_lt h
  obtain ⟨k,r,m₀⟩ := mem_times.mp h
  have a : k ≤ depthOf y i := r.range
  have d : ¬ (o < Repair.length (piles n z i) ∨ k < depthOf y i) :=
    fun x => b (drift_older v u m r m₀ x)
  rw [show depthOf y i = k by omega]
  exact ⟨by omega,m₀⟩

open Skew
variable {U H : Type} [Fintype U] {B : Family F (Fin n) U}
  {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}

theorem increased (e : Look A z P₀)
    (g : Repair.length (piles n z i) < Repair.length (piles n (hopBack z) i)) :
    e.guide.stage.level i = 2 := by
  rw [pop_length e,Look.stored,Front.Save.record] at g
  split at g
  · rename_i a
    rw [← e.guide.stage.common i]
    exact a.1
  rw [Front.Save.update] at g
  split at g
  · assumption
  split at g
  · have u := Repair.length_resize (piles n z i) ((piles n z i).1-elapsed z)
    omega
  exact (lt_irrefl _ g).elim

end Light
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

import NR15.Flag.LobbyServe


set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 Finset Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle Veil Veil.Release
open NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open Phys.Reader
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n h k : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {a : Layout p S n} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {s : S ⊆ S₀} {c d : Upper (Fin n)} {α β : Spin.Structure (Fin n)}
    {f ρ φ : Fin n → Fin n} {π q τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ l l' : ℤ} {j i : Fin n} {P : Set (Fin n)}


def PayIn (c : Upper (Fin n)) (f : Fin n → Fin n) (π q : Fin n → ℤ) :=
  ∀ i ∈ c.zone, i ≠ f i → q (f i) + q i = π (f i) + π i

theorem PayIn.stretched (t : PayIn c f π q) (v : i ∈ c.zone)
    (y : f i = j) : q i = stretch π j (q j - π j) i := by
  subst j
  unfold stretch
  split
  · rename_i h
    rw [h]
    omega
  rename_i h
  have k := t _ v (Ne.symm h)
  omega

theorem restretch (b : π i = stretch η j l i)
    (h : q i = stretch π j δ i) : q i = stretch η j (l + δ) i := by
  simp only [stretch] at b h ⊢
  split_ifs at * <;> omega

namespace Match
open Wedge.Recover Ledger
variable {V : Type} [Fintype V] [DecidableEq V] {B : Base V n} {D : V → Act F n}
    (m : Matches (menu a c π q σ) f d)
    (sep : c.Separate) (z : d.zone = c.zone) (tags : Labels f ρ c) (t : PayIn c f π q)
include m sep z tags t

theorem retain (v : Synced (.refl _) B D c ρ π σ) :
    Synced (.refl _) B D d f q σ := by
  refine ⟨v.valid,?_,fun i b => v.all i (by rwa [← hidden m z])⟩
  intro g
  obtain ⟨l,α,u,w⟩ := v.hit g
  obtain ⟨i,r,_⟩ := w.home
  have p (k) (b : k ∈ α.zone) : f k = (D g).pin :=
    (named tags u b).1.trans (w.pin k b)
  have R := site m sep z u r
  rw [p i r] at R
  refine ⟨_,α,R,w.reach,w.zone,p,?_,w.hue⟩
  intro k b
  exact restretch (w.fee k b) (t.stretched (u.zone b) (p k b))

theorem history (v : History (mates a) k c ρ π σ E η δ) :
    History (mates a) k d f q σ E (blend (.refl _) c η q) δ := by
  cases v with
  | base e =>
    rw [flat e]
    exact .base (fun i => by rw [hidden m z];exact e i)
  | atop w p y b o a r g =>
    rw [blend_twice (hidden m z).symm]
    exact .atop w p y (retain m sep z tags t b) o a r g

end Match

end NR15.Flag.Lobby

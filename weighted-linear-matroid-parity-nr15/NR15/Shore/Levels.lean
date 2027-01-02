import NR15.Shore.Together
import NR15.Root.HiWick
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


structure Floors (f g : Replace.Packet F) (cap : Fin n → ℕ) (d : ℕ) : Prop where
  left : Pine.Shape n f
  right : Pine.Shape n g
  fits : ∀ i, cap i ≤ count f i f.1
  uniform : ∀ {k}, k < f.1 → ∀ {i}, i ∈ Old.area n f k → ∀ {a}, 0 < a →
    count f i k + a ≤ cap i → ∀ j ∈ Old.area n f k, count f j k + a ≤ cap j
  link : ∀ {k}, k < f.1 → ∀ {i}, i ∈ Old.area n f k → count f i k + d ≤ cap i →
    ∃ l, Coupled n f g k l

theorem floors {L : List (Ridge.Stroke F n)} (c : Registry n x f) (v : Registry n y g)
    (h : Level.Sound n x) (w : Level.Sound n y) (a₀ : Ridge.Trail (Ridge.deck n x) (Ridge.deck n y) L)
    (s₀ : ∀ r ∈ L, Ridge.Stable r) :
    Floors f g (fun i => Ridge.low (Ridge.deck n y) i L) 2 := by
  refine ⟨c.marked,v.marked,fun i => (a₀.start i).trans_eq (c.height i).symm,?_,
    fun {_} u {_} m => pair_low c v h w a₀ s₀ u m⟩
  intro k z i m a l e j t₀
  cases a with
  | zero => omega
  | succ a => exact even_low c h a₀ z m t₀ e

namespace Floors
variable (w : Floors f g cap d)
include w

theorem inverse (m : i ∈ Q l) (e : count g i l + d ≤ cap i) (p : 0 < d) :
    ∃ k, Coupled n f g k l := by
  have c := w.fits i
  obtain ⟨k,h,b,z⟩ := selected (show count g i l < count f i U by omega)
  obtain ⟨l',r⟩ := w.link h b (by omega)
  have u := unique (r.mem.mp b) m ((r.count i b).symm.trans z)
  exact ⟨k,u ▸ r⟩

theorem budget (p : 0 < d) (i : Fin n) : cap i + 1 ≤ count g i V + d := by
  by_contra h
  obtain ⟨k,r,b,z⟩ := selected (show count g i V < count f i U by have := w.fits i;omega)
  obtain ⟨l,u⟩ := w.link r b (by omega)
  have := (u.count i b).trans_lt (inc (u.mem.mp b) u.right)
  omega

theorem constant (p : 0 < d) (m : i ∈ Q l) (u : d ≤ a)
    (e : count g i l + a ≤ cap i) (t : j ∈ Q l) : count g j l + a ≤ cap j := by
  obtain ⟨k,r⟩ := w.inverse m (by omega) p
  rw [←r.count i (r.mem.mpr m)] at e
  rw [←r.count j (r.mem.mpr t)]
  exact w.uniform r.left (r.mem.mpr m) (p.trans_le u) e _ (r.mem.mpr t)

end Floors

end NR15.Root.High.Logbook

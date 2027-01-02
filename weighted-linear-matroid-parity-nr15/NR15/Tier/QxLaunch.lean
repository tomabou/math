import NR15.Tier.QwEffect
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

open Book.Double
variable {u : Supply F} {live : Mem Bool} {δ : ℝ} {solve : Book.Solver F} {k : ℕ}

open NR15.Tier.Track NR15.Height

open Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {M : Mem (Front.Pile F)} {D : ℕ} {J : Type*} {T : J → ℝ}
open Segments


/-- The actual initial argument uses the compact page book and twice as many
addresses as the archive, with two abstract tree nodes per band. -/
abbrev Job (F : Type) := Opaque F × Mem Bool

def frame (x : Job F) : Stock F :=
  ((x.1.1,x.2),make x.1,enumerate x.1.1.2.1 x.1.1.1.1)

def revise (x : Packing.Launch F) (lit bands : ℕ) : Packing.Launch F :=
  (2*x.1,x.2.1,x.2.2.1,((lit+2*bands+1,x.2.2.2.1.2),x.2.2.2.2))

def ready (x : Job F) : Packing.Launch F :=
  revise (frame x).launch (frame x).2.2.1 (ends x.1.1).1

def mounted (u : Supply F) (M : Mem (Front.Pile F)) (live : Mem Bool) : Packing.Launch F :=
  (2*u.1.2.1,(stock u live).table,(stock u live).board,reg u (make (skin u,M)) (ends u).1)

theorem ready_eq (h : Plan u.1.1 u) (g : Positive u.1.1 u) (m : Uses u.1.1 u.1.2 M)
    (d : ∀ t < u.1.2.1, Shaped u.1.1 u t) (live : Mem Bool) :
    ready ((skin u,M),live) = mounted u M live := by
  obtain ⟨v,w⟩ := owner_fee h g m d
  let r : Rack F := make (skin u,M)
  let a : Stock F := ((skin u,live),r,enumerate u.2.1 u.1.1)
  change revise a.launch (enumerate u.2.1 u.1.1).1 (ends (skin u)).1 = _
  rw [shade_count,ends_skin]
  have z : r = ((run u u.1.2.1).1,(run u u.1.2.1).2.1,r.2.2) :=
    Prod.ext v (Prod.ext w rfl)
  dsimp only [a]
  conv => lhs; rw [z]
  rfl

def trial (solver : Book.Solver F) (x : Job F) := (ready x).answer solver

def trialTime (δ : ℝ) (n slots lit D bands j : ℕ) :=
  max (batchTime n slots lit D)
    (tariff (9/4+δ) (lit+2*bands+1) (n+n+(2*bands+2*bands)+1) j)

structure Accepted (δ : ℝ) (solver : Book.Solver F) (C : ℕ) (x : Job F) (t : ℝ) : Prop where
  pre : ∃ D, Bounded x.1.2 x.1.1.1.1 D ∧
    batchTime x.1.1.1.1 x.1.1.1.2.1 (shade x.1.1.1.1 x.1.1).card D ≤ t
  bands : (ends x.1.1).1 ≤ 4*(shade x.1.1.1.1 x.1.1).card + 2
  proper : ∃ z : Region, (ready x).Allowed solver (9/4+δ) z C ∧
    (shade x.1.1.1.1 x.1.1).card ≤ z.m ∧ x.1.1.1.1 ≤ z.N ∧
    tariff (9/4+δ) z.m z.N ((ready x).total solver) ≤ t

end NR53.Recovery.Mid.Fir.Fast

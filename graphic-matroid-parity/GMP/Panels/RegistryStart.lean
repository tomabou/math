import GMP.Panels.RegistryInit
import GMP.Panels.RegistryPopulate

/-!
# Charging the initial labels and the active-row insertions

A caller already possessing a seeded store can pass its length and
transfer ownership to fromStore. Standalone setup starts from metadata.
-/

namespace GMP.Panels.Registry

open GMP.Cost GMP.Structures.Mutations GMP.Shell Colors

variable {S : Type} (p : Listener S)

def fromStore (z : ℕ × Store × S) : Run (State S) :=
  Cost.bind (frame identity (z,z.1)) fun t =>
  let r := frame (populate p) (t.2,t.1)
  (((r.1.1,r.1.2.1),r.1.2.2),r.2)

def setup (z : Array Meta × S) : Run (Array Meta × State S) :=
  Cost.bind (frame Seed.init (z.2,z.1)) fun t =>
  Cost.bind (Cost.size t.2.1) fun n =>
  frame (fromStore p) (t.2.1,n,t.2.2,t.1)

theorem fromStore_checked (h : Checked Bit p) : Checked Bit (fromStore p) := by
  certify_cost [Checked.frame (W := ℕ × Store × S) identity_checked,
    Checked.frame (W := Palette) (populate_checked p h)]

theorem setup_checked (h : Checked Bit p) : Checked Bit (setup p) := by
  certify_cost [Checked.frame (W := S) Seed.init_checked,
    Checked.frame (W := Array Meta) (fromStore_checked p h)]

variable {p} {R : Model S} {s : S} {a : Store} {n c k : ℕ} {u : Front (Fin n)}
  {raw : Array Meta}

theorem Registration.fromStore (funded : Funded p (Legal n) R c) (rep : Rep u a)
    (empty : R s 0 k) :
    let z := Registry.fromStore p (n,a,s)
    ∃ j, Registration R u (Equiv.refl _) z.1 j ∧ z.2+j ≤ k+(c+19)*n+9 := by
  obtain ⟨same,j,active,pay⟩ := populate_spec funded rep empty
  simp only [Registry.fromStore,Cost.bind,frame,same,identity_cost]
  refine ⟨j,⟨identity_spec n,rep,active⟩,?_⟩
  rw [show c+19 = c+5+14 by omega, Nat.add_mul]
  omega

theorem Registration.setup (funded : Funded p (Legal n) R c) (seed : Seed.Fits raw u)
    (empty : R s 0 k) :
    let z := Registry.setup p (raw,s)
    z.1.1 = raw ∧ ∃ j, Registration R u (Equiv.refl _) z.1.2 j ∧
      z.2+j ≤ k+(c+52)*n+19 := by
  obtain ⟨same,rep,pay⟩ := Seed.init_spec seed
  obtain ⟨j,reg,bill⟩ := Registration.fromStore funded rep empty
  simp only [Registry.setup,Cost.bind,frame,Cost.size,same,seed.size]
  refine ⟨trivial,j,reg,?_⟩
  rw [show c+52 = c+19+33 by omega,Nat.add_mul]
  omega

theorem Registration.initial (funded : Funded p (Legal n) R c) (rep : Rep u a)
    (empty : R s 0 k) :
    let z := Registry.fromStore p (n,a,s)
    ∃ j, Registration R u (Equiv.refl _) z.1 j ∧
      z.2+allowance c u j ≤ k+(c+19)*n+9+(2*c+40)*(n*n.log2) := by
  obtain ⟨j,rep',pay⟩ := Registration.fromStore funded rep empty
  exact ⟨j,rep',by have h := allowance_le c u j; omega⟩

end GMP.Panels.Registry

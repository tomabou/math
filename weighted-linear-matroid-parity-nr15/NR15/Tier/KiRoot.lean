import NR15.Tier.KhSite
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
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
  {I : Type*}

def amount (δ : ℝ) (u : Supply F) (y : Packing.Choice) :=
  tariff (9/4+δ) ((shade u.1.1 u).card + u.1.2.1 + 1)
    (u.1.1+(u.1.2.1+u.1.2.1)+1) (labels u.1.1 y).card

theorem paid_test (x : I → Supply F × Mem Bool)
    (e : 0 < δ) (t : ∀ i, Suitable (x i).1 (x i).2 solve δ k) :
    Paid F x (fun i => test solve (x i))
      (fun i => amount δ (x i).1 (test solve (x i))) := by
  unfold Suitable at t
  choose h q using t
  have p := paid_root x h (by linarith : 2 < 9/4+δ) q
  simpa only [Plan.volume,Plan.forest,size,width] using! p

theorem tested (F : Type) [Field F] [DecidableEq F] (e : 0 < δ) :
    ∃ p : (Supply F × Mem Bool) → Packing.Choice,
    ∃ Good : (Supply F × Mem Bool) → Prop,
    (∀ {n : ℕ} [NeZero n] {u : Supply F} {live : Mem Bool}
      {c : Upper (Fin n)} {root ρ : Fin n → Fin n}
      {π f : Fin n → ℤ} {s : Fin n → Bool} {P : FamilyOut F (Fin n)}
      {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
      {A : Form F (Fin n → F)},
      Station n u live c root ρ π f s P A₀ A →
        Good (u,live) ∧ Verdict c.zone s P A₀ f A (p (u,live))) ∧
    (∀ (x : I → Supply F × Mem Bool), (∀ i, Good (x i)) →
      Paid F x (fun i => p (x i)) (fun i => amount δ (x i).1 (p (x i)))) := by
  obtain ⟨p,k,d⟩ := Roof.program F e
  refine ⟨test p,fun a => Suitable a.1 a.2 p δ k,?_,fun x => paid_test x e⟩
  exact fun q => q.tested e d

end NR53.Recovery.Mid.Fir


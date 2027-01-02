import NR15.Leaflet.Panel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Leaflet

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner

def clamp (L : Set (Fin n)) (p : Fin n → ℤ) (x : Fin n) :=
  if x ∈ L then p x else 0

theorem bound (u : Roots root a χ p h K M) (g : Handoff.Inside L a)
    (q : Set.EqOn p' p L) (w : Set.EqOn π (startPrices h a p) L) :
    ∃ T : Fin n → FamilyOut F (Fin n), (∀ j ∈ centers a L,
      Shelf (Branched.signs χ) p' h j (part a j) (T j)) ∧
      (∀ j ∈ centers a L, Past h π p' j (part a j)) ∧
      (∀ i, i ∈ L ↔ a i ∈ centers a L) := by
  have c (i : Fin n) : i ∈ L ↔ a i ∈ centers a L :=
    ⟨fun v => ⟨(g _ _ (u.fixed i)).mpr v,u.fixed _⟩,fun v => (g _ _ (u.fixed i)).mp v.1⟩
  have m (j : Fin n) (k : j ∈ centers a L) : part a j ⊆ L :=
    fun i t => (c i).mpr (by rw [show a i = j from t];exact k)
  have z (j : Fin n) (k : j ∈ centers a L) : ∃ P, Shelf (Branched.signs χ) p' h j (part a j) P := by
    obtain ⟨P,e⟩ := u.shelves j k.2
    exact shelf e (q.mono (m j k))
  choose! T h₀ using z
  refine ⟨T,h₀,?_,c⟩
  intro j k i t
  refine ⟨u.valid i,?_⟩
  rw [w (m j k t),q (m j k t),startPrices,show a i = j from t]

theorem narrow (u : Roots root a χ p h K M) (g : Handoff.Inside L a) :
    ∃ T : Fin n → FamilyOut F (Fin n), (∀ j ∈ centers a L,
      Shelf (Branched.signs χ) (clamp L p) h j (part a j) (T j)) ∧
      (∀ j ∈ centers a L, Past h (startPrices h a p) (clamp L p) j (part a j)) ∧
      (∀ i, i ∈ L ↔ a i ∈ centers a L) :=
  bound u g (fun _ m => ite_eq_left m) (fun _ _ => rfl)

theorem aligned (u : Roots root a χ p h K M) : Ridge.Aligned ⟨a,h⟩ :=
  Meter.aligned (u:=⟨a,p,h,K,fun _ => 0,fun _ _ => 0⟩) u

end NR15.Leaflet

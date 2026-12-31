import NR53.TieLabShrink

/-! Read ordinary challenge distance from any specified subset of represented top owners. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Branched.Rescan.Renew
open Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]
open Rack Recovery Recovery.Book
open NR53.Interval Front Ordinary
open Skew Skew.Hubs Wedge Wedge.Recover
open Recovery.Extract Substitute.Pool
universe u
variable {δ : ℝ} {k : ℕ}
variable {r p h n : ℕ} {E : Mat F r p} {P : NR53.Prices r h} {w : Fin p → ℤ}
  {s : Answer} {f : Mem ℕ} {x : Data F} {U H : Type} {D : Skew.Family F (Fin n) U}
  {R : Hubs D H} {g : Fin n → Prop} {m : Fin n → Fin n}
  {b : ↥(chosen r s.2) → Fin n}

theorem terminal_near [Fintype U] {Y : Drive F} (j : EndGraph R (litData Y) g m)
    (sl : sparse R (litData Y)) (d : Function.Injective R.tip)
    (inj : Function.Injective b) (same : ∀ i, (∃ k, b k = i) ↔ ∃ k, g k ∧ m k = i)
    (row : ∀ i, (b i).val < (litData Y).1.2) (u : ∀ i, f i.val.val = (b i).val)
    {T : Selection r} (sub : T ⊆ chosen r s.2) {G : Finset H}
    (q : ∃ v, Mix (virtuals R) (others R g ∩ ↑G) v ∧
      testAxes (matrixForm D.form) (removed b T) v ≠ 0) :
    (compact (litData Y)).Nearby T.card (4*G.card) := by
  obtain ⟨h₁,h₂⟩ := assigned j inj same row u
  have l := j.view.length
  subst n
  have v := ready j sl d
  obtain ⟨o⟩ := v.numbered (litData Y).2.2.1
  obtain ⟨e,hq,_⟩ := v.assignment h₂ (litData Y).2.2.1
  exact (v.fit o).near (Ready.describes (Packing.shown j h₁) o) sub (e:=e) hq q

end NR53.Branched.Rescan.Renew

import NR15.Port.Ports
import NR15.Tier.WqState
import NR53.RestitchProject
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Branched.Restitch NR53.Skew
open NR53.Postorder NR53.Postorder.Split NR53.Wedge.Spin.Crop
variable {f g : Refill.File F} {a : Fin m ↪ Fin n} {i j₀ : Fin m}
  {c : Upper (Fin n)} {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {G K : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ : Replace.Packet F}
  {Z : Set (Fin n)} {z : Shelf F}

/-- The old and new row order may be unrelated.  For the priority
condition only the most recent containing set and the price matter. -/
structure Reindex (f g : Refill.File F) (a : Fin m ↪ Fin n) : Prop where
  slots : Slots a (Refill.tag f n) (Refill.tag g m)
  contain : ∀ o < f.count, ∀ i, Selected f n o i → i ∈ Set.range a
  pivot : ∀ o < f.count, ∃ i, (f.flags o).1 = (a i).val
  cost : ∀ i, f.table.2 (a i).val = g.table.2 i.val

namespace Reindex
variable (v : Reindex f g a)
include v

theorem matchAt (l : k < f.count) : Vote.Match f g a k k := by
  refine ⟨v.slots.zone _ l,v.contain _ l,?_,(v.slots.time _ l).symm⟩
  intro i
  refine ⟨v.slots.pin _ l i,?_⟩
  intro h
  obtain ⟨j,b⟩ := v.pivot _ l
  have t : (g.flags k).1 = j.val := v.slots.pin _ l j b
  rw [Fin.ext (h.symm.trans t)]
  exact b

theorem prev (l : k ≤ f.count) (i : Fin m) :
    f.price n k (a i) = g.price m k i ∧ extent f n (a i) k = extent g m i k ∧
      (favored f n (a i) k ↔ favored g m i k) := by
  induction k with
  | zero => exact ⟨v.cost i,rfl,Iff.rfl⟩
  | succ k ih =>
    obtain ⟨p,e,u⟩ := ih (Nat.le_of_succ_le l)
    have q := v.matchAt l
    rw [Vote.price_succ,Vote.price_succ,Restitch.extent,Restitch.extent,favored,favored]
    by_cases h : Selected g m k i
    · have b := (q.area i).mp h
      simp only [h,b,ite_true,q.pin,q.len,p,q.card,q.wide]
      exact ⟨trivial,trivial,trivial⟩
    · have b := mt (q.area i).mpr h
      simp only [ite_eq_right h,ite_eq_right b]
      exact ⟨p,e,u⟩

theorem priority (p : Priority f n) : Priority g m := by
  intro o l j b i h t w u d
  have h₀ : o < f.count := l.trans_eq v.slots.length
  have r := v.matchAt h₀
  obtain ⟨i₁,i₂,i₃⟩ := v.prev h₀.le i
  obtain ⟨j₁,j₂,j₃⟩ := v.prev h₀.le j
  apply j₃.mp
  refine p o h₀ _ ((r.pin _).mpr b) _ ((r.area _).mp h) (i₃.mpr t)
    (i₁.trans (w.trans j₁.symm)) ?_ (j₂.trans_le (d.trans_eq i₂.symm))
  have a₁ : (Refill.tag f n).col o (a i) = f.vectors o (a i).val :=
    rectangle_in f.vectors h₀ (a i).isLt
  have a₂ : (Refill.tag g m).col o i = g.vectors o i.val := rectangle_in g.vectors l i.isLt
  rwa [← a₁,← v.slots.row o h₀,a₂]

end Reindex


end NR15.Port

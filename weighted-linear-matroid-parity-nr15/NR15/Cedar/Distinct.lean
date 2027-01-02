import NR15.Cedar.Unique
import NR15.Cedar.Match
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {hh : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}
variable {a₀ a₁ : Entry F} {q q' : List (Entry F)}
open NR15.Vote

open NR53.Wedge.Spin
variable {θ : Bool} {α : Spin.Structure (Fin n)} {π σ : Fin n → ℤ} {P : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {x' : Refill.File F}
open NR53.Branched.Restitch
variable {e : Fin m ↪ Fin n} {G : Set (Fin n)} {ρ : ℕ → Fin n → ℕ}

theorem Distinct.crop (d : Distinct n f) (l : Legal n f)
    (w : Crop.Slots e (orderTag n f) (orderTag m g))
    (u : ∀ k < f.1, Old.area n f k ⊆ Set.range e) : Distinct m g := by
  have c : g.1 = f.1 := w.length
  have y (k) (h : k < f.1) : Old.area n f k = e '' Old.area m g k := by
    ext i
    constructor
    · intro q
      obtain ⟨j,rfl⟩ := u k h q
      exact ⟨j,(w.zone k h j).mpr q,rfl⟩
    rintro ⟨j,s,rfl⟩
    exact (w.zone k h j).mp s
  have v (k) (h : k < f.1) : ∃ i, (f.2.1.2 k).1 = (e i).val ∧ (g.2.1.2 k).1 = i.val := by
    obtain ⟨j,s,t⟩ := l.named k h
    obtain ⟨i,rfl⟩ := u k h s
    exact ⟨i,t,w.pin k h i t⟩
  intro k a b q m n
  have t := a.trans_eq c
  have s := q.trans_eq c
  refine d k t b s (by rw [y k t,y b s,m]) ?_
  obtain ⟨i,r,z⟩ := v k t
  obtain ⟨j,e,f⟩ := v b s
  rw [r,e,show i = j from Fin.ext (z.symm.trans (n.trans f))]

theorem Twin.distinct (a : Twin n x x') (d : Distinct n x.tape) : Distinct n x'.tape := by
  intro k v l w h t
  have z := (show k < x'.count from v).trans_eq a.count.symm
  have e := (show l < x'.count from w).trans_eq a.count.symm
  have m (k) (d : k < x.count) : (x.tape.2.1.2 k).1 = (x'.tape.2.1.2 k).1 := by
    obtain ⟨i,h,_⟩ := a.old.named k d
    exact ((a.same k d).data ⟨i,h⟩).1
  exact d k z l e ((a.same k z).1.trans (h.trans (a.same l e).1.symm))
    ((m k z).trans (t.trans (m l e).symm))


end NR15.Cedar

import NR15.Cedar.Match
import NR15.Tier.WrMono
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

theorem crop (w : Crop.Slots e (orderTag n f) (orderTag m g)) (a : StrictMono e)
    (s : Sorted n f) (u : ∀ k < f.1, Old.area n f k ⊆ Set.range e) :
    Sorted m g := by
  intro k l _ b c
  have t : g.1 = f.1 := w.length
  have p : l < f.1 := c.trans_eq t
  have r {k} (h : k < f.1) : Old.area m g k = e ⁻¹' Old.area n f k := Set.ext (w.zone _ h)
  rcases s k l (Nat.zero_le _) b p with d|⟨o,h,j,b',e',i,v,q⟩
  · left
    rw [r (b.trans p),r p]
    exact Set.preimage_mono d
  obtain ⟨i,rfl⟩ := u o (j.trans p) v
  refine Or.inr ⟨o,h,j,?_,?_,i,?_,?_⟩
  · rw [r (b.trans p),r (j.trans p)]
    exact Set.preimage_mono b'
  · rw [r p,r (j.trans p)]
    exact e'.preimage _
  · rw [r (j.trans p)]
    exact v
  intro k m
  exact a.lt_iff_lt.mp (q _ ((w.zone _ p _).mp m))

theorem order_sort {w c : Mem Bool} {r d : ℕ}
    (v : Assign (Restart.sort w c r) e (fun i => c i.val))
    (g : ∀ i : Fin n, c i.val = true ↔ i.val < d) : StrictMono e := by
  intro i j t
  let a := fun k => w k && c k
  let b := fun k => w k && !c k
  let d₀ := enumerate a r
  let h := enumerate b r
  have u (i) : (Restart.concat d₀ h).2 i.val = (e i).val := v.label i
  have z : d₀.1 + h.1 = m := v.size
  have q : i.val < j.val := t
  have j' := j.isLt.trans_eq z.symm
  by_cases x : j.val < d₀.1
  · change (e i).val < (e j).val
    rw [← u,← u,Restart.concat_at _ _ (q.trans j'),Restart.concat_at _ _ j',
      ite_eq_left (q.trans x),ite_eq_left x]
    exact enum_mono r a _ _ q x
  have s (i : Fin m) : i.val < d₀.1 ↔ (e i).val < d := (v.row i).trans (g _)
  by_cases y : i.val < d₀.1
  · exact ((s i).mp y).trans_le (not_lt.mp (mt (s j).mpr x))
  change (e i).val < (e j).val
  rw [← u,← u,Restart.concat_at _ _ (q.trans j'),Restart.concat_at _ _ j',
    ite_eq_right y,ite_eq_right x]
  have z' : j.val - d₀.1 < h.1 := by omega
  exact enum_mono r b _ _ (by omega) z'


end NR15.Cedar

import NR15.Tier.RcInterval
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Phase
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR15.Height NR15.Tier.Track Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {m t k l : ℕ}
  {κ ω ν : Archive F (Fin n)} {π : Fin n → ℤ} {Δ : Finset (Fin n)} {cut : ℕ → Option ℤ}

def picked (κ : Archive F (Fin n)) (Δ : Finset (Fin n)) (k : ℕ) :=
  Δ.filter (fun i => κ.zone k i)

theorem picked_exact (κ : Archive F (Fin n)) (Δ : Finset (Fin n)) (k : ℕ) :
    Exactly (↑Δ) {i | κ.zone k i} (picked κ Δ k).toList := by
  intro i
  rw [Finset.mem_toList, picked,mem_filter]
  exact and_comm

def shifted (κ : Archive F (Fin n)) (π : Fin n → ℤ) (Δ : Finset (Fin n)) : Archive F (Fin n) :=
  ⟨(κ.count,(κ.width,fun i =>
    let b := κ.flags i
    (b.1,b.2.1,b.2.2.1 - weight π (picked κ Δ i).toList,b.2.2.2)),κ.packet.2.2),κ.axes⟩

theorem regraded (κ : Archive F (Fin n)) (π : Fin n → ℤ) (Δ : Finset (Fin n)) :
    Regraded κ (shifted κ π Δ) 1 π (↑Δ) := by
  refine ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,?_⟩
  intro i h Z v a
  rw [one_mul]
  have b : Z.toFinset = picked κ Δ i := by
    ext j
    rw [List.mem_toFinset,← Finset.mem_toList]
    exact (a j).trans (picked_exact _ _ _ j).symm
  change _ - weight π (picked κ Δ i).toList = _
  rw [sum_weight _ _ (nodup_toList _),sum_weight _ _ v,toList_toFinset,b]
  rfl

end NR15.Root.Phase

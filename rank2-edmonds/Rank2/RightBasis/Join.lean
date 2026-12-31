import Rank2.RightBasis.Block
import Rank2.UniformElim.Combinations

/-! Row priority is expressed on the reversed matrix. Reversing the
names again gives exactly the suffix span needed for recovery. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.RightBasis
open Pencil UniformElim
variable {n p m k r : ℕ} {K : Type} [Field K] {a : Data n p m K} {u v : Book m}
  {t : Support u.count} {s : Support (n*p)} {P : Matrix (Fin (n*p)) (Fin u.count) K}

def reversed (a : Data n p m K) (u : Book m) : Matrix (Fin u.count) (Fin (n*p)) K :=
  (flat a u).submatrix Fin.revPerm (Equiv.refl _)

theorem row_name (a : Data n p m K) (u : Book m) (i : Fin u.count) :
    (fun z => reversed a u i (finProdFinEquiv z)) = col a (u.pick i.rev) := by
  funext z
  simp only [reversed,flat,Matrix.submatrix_apply,Equiv.refl_apply,Equiv.symm_apply_apply]
  rfl

namespace Filtered

theorem earlier (hv : Filtered u t u.count v) (j : Fin v.count) :
    ∃ l, u.pick l = v.pick j := by
  obtain ⟨l,_,_,he⟩ := (hv.mem _).mp (Set.mem_range_self j)
  exact ⟨l.rev,he⟩

theorem later (hv : Filtered u t u.count v) {l : Fin u.count} (hl : t l = true) :
    ∃ j, v.pick j = u.pick l.rev :=
  (hv.mem _).mpr ⟨l,l.isLt,hl,rfl⟩

theorem suffix_mem (hv : Filtered u t u.count v) (hu : StrictMono u.pick)
    (hs : Selected (reversed a u) r P t s) (hp : Priority (reversed a u) P)
    {x : Fin m} {j : Fin u.count} (hx : x ≤ u.pick j) :
    col a (u.pick j) ∈ space (thin a v.pick) (suffix v.pick x) := by
  have he := hp.row_mem hs j.rev finProdFinEquiv (space (thin a v.pick) (suffix v.pick x))
  rw [row_name,Fin.rev_rev] at he
  apply he
  intro i hi ht
  rw [row_name]
  obtain ⟨l,hl⟩ := hv.later ht
  rw [← hl]
  have hc : x ≤ v.pick l := by
    rw [hl]
    exact hx.trans (hu.monotone (by simpa using Fin.rev_le_rev.mpr hi))
  exact col_mem (a := thin a v.pick) (i := l) (by simp [suffix,hc])

theorem basis (hv : Filtered u t u.count v) (hu : Loose a u k)
    (hs : Selected (reversed a u) r P t s) (hp : Priority (reversed a u) P) :
    Ready a v k := by
  have ht : spanOf a u = spanOf a v := by
    apply le_antisymm
    · refine space_le (fun j _ => ?_)
      exact space_mono (thin a v.pick) (Support.le_all _)
        (hv.suffix_mem hu.order hs hp (j:=j) le_rfl)
    · refine space_le (fun j _ => ?_)
      obtain ⟨l,hl⟩ := hv.earlier j
      change col a (v.pick j) ∈ _
      rw [← hl]
      exact col_mem (a := thin a u.pick) (i := l) rfl
  refine ⟨⟨hv.order,?_,?_⟩,?_⟩
  · intro j
    obtain ⟨l,hl⟩ := hv.earlier j
    rw [← hl]
    exact hu.floor _
  · intro x hx
    refine (show space (thin a u.pick) (suffix u.pick x) ≤ _ from space_le ?_)
      (hu.covers x hx)
    intro j hj
    exact hv.suffix_mem hu.order hs hp (j := j) (by simpa [suffix] using hj)
  · have hr := hs.pivot.rank
    rw [reversed,Matrix.rank_submatrix,rank_flat,ht] at hr
    rw [rank_flat,hr,hv.card hu.order,hs.rows_card]

end Filtered
end Rank2.RightBasis

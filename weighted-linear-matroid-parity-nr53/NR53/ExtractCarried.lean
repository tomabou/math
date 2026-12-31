import NR53.ExtractMap

/-! Transport the singleton set through the ordinary permutation. These identities also apply to answers that do not attain a maximum tie. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
namespace Extract
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N}
variable {r : ℕ} {L T : Selection r} {V : Selection x.r}
  {e : ↥L ≃ ↥(loose x.r x.k)} {u : ↥L → Fin N}

def removed (u : ↥L → Fin N) (T : Selection r) :=
  (univ.filter (fun i : ↥L => i.val ∉ T)).image u

theorem removed_iff {j : Fin N} :
    j ∈ removed u T ↔ ∃ i : ↥L, i.val ∉ T ∧ u i = j := by simp [removed]

theorem omitted (m : ∀ i, singlesAt a (e i) = u i) :
    removed u (carry e.symm (x.left y)) = fixed a y := by
  ext j
  rw [removed_iff,fixed_iff]
  constructor
  · rintro ⟨i,v,rfl⟩
    refine ⟨e i,?_,m i⟩
    rw [← carry_mem (e:=e.symm),e.symm_apply_apply]
    exact v
  · rintro ⟨i,v,rfl⟩
    exact ⟨e.symm i,mt (carry_mem i).mp v,by rw [← m,e.apply_symm_apply]⟩

omit [Field F] in
theorem carried (m : ∀ i, singlesAt a (e i) = u i) {A : Set (Fin x.c)} {C : Set (Fin x.a)} :
    a.root A C (carry e T) = (↑(removed u T) : Set (Fin N)) ∪ support d (pureAt a) A C := by
  ext i
  constructor
  · rintro (⟨j|j,t,rfl⟩|v)
    · exact .inr (.inl ⟨j,t,rfl⟩)
    · have g := (mem_sdiff.mp (show j.val ∈ loose x.r x.k \ carry e T from t)).2
      exact .inl (removed_iff.mpr ⟨e.symm j,fun y => g
        (carry_iff.mpr ⟨e.symm j,y,by rw [e.apply_symm_apply]⟩),by rw [← m,e.apply_symm_apply];rfl⟩)
    · exact .inr (.inr v)
  · rintro (t|⟨j,t,rfl⟩|v)
    · obtain ⟨j,w,rfl⟩ := removed_iff.mp t
      exact .inl ⟨.inr (e j),mem_sdiff.mpr ⟨(e j).property,mt (carry_mem j).mp w⟩,m j⟩
    · exact .inl ⟨.inl j,t,rfl⟩
    · exact .inr v

end Extract
end NR53.Recovery

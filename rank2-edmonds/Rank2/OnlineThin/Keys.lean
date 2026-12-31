import Rank2.Forest.DetectPins
import Rank2.OnlineThin.Filter
import Rank2.OnlineThin.Flags

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Address J]

/-- The labels are a vector in address order. An application of the
embedding is exactly one vector read. -/
def labelOf (s : Finset J) (t : Names ↥s) : Choice J :=
  ⟨t.n,⟨fun i => t.atPos i, Subtype.val_injective.comp t.inj⟩⟩

noncomputable def keys (s : Finset J) : Choice J :=
  labelOf s (Names.fixed ↥s)

theorem keys_card (s : Finset J) : (keys s).1 = s.card :=
  (Names.fixed ↥s).count.trans (Fintype.card_coe _)

theorem keys_mem (s : Finset J) (i : J) : i ∈ Set.range (keys s).2 ↔ i ∈ s := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ((Names.fixed ↥s).atPos j).property
  · intro hi
    obtain ⟨j,hj⟩ := (Names.fixed ↥s).all ⟨i,hi⟩
    exact ⟨j,congrArg Subtype.val hj⟩

variable [Fintype I] [Fintype J] [Field K] [DecidableEq K] [DecidableEq J]
    {M : Matrix I J K} {P : Matrix J I K} {r : ℕ}

theorem pin (h : Pivot M r P) :
    let z := keys (nonzero (actualFlags P))
    z.1 = r ∧ ∃ u : Fin z.1 ↪ I, Pinned M P u z.2 := by
  obtain ⟨f,q,h⟩ := h
  have hf := actual_pattern P
  have he := (keys_card _).trans (nonzero_size h hf)
  generalize hs : keys (nonzero (actualFlags P)) = s at he ⊢
  subst r
  refine ⟨rfl,f,?_,h.offCol,h.onRows,h.exact⟩
  intro j hj i
  apply h.offRow j _ i
  intro e
  apply hj
  rw [← hs]
  exact (keys_mem _ _).mpr ((pattern_exact h hf j).mpr e)

noncomputable def label (s : Finset J) : Select A (Choice J) :=
  grant (s.card+1) (.label (keys s))

theorem index_work (I : Type) [Address I] [Listing I] [Fintype I] :
    (Names.index I).work ≤ listCost (Listing.fee I+1) (Fintype.card I+1) := by
  have hh : (Listing.make (I:=I) ()).work ≤ listCost (Listing.fee I) (Fintype.card I+1) := by
    apply (Listing.work (I:=I)).trans
    rw [Listing.length]
    unfold listCost
    gcongr
    · exact limit_mono (by omega)
    omega
  have hrate := Nat.mul_le_mul_right (Fintype.card I+1+1)
    (show 1 ≤ Online.limit (Fintype.card I+1) by unfold Online.limit; omega)
  simp only [Names.index,(drain_spec _ _).2.1,Listing.length]
  unfold listCost at *
  rw [Nat.succ_mul (Listing.fee I),Nat.mul_assoc 512]
  rw [Nat.mul_assoc 512] at hh
  omega

@[noinline, nospecialize] def labelFF (s : Finset J) :
    FF (label (A:=A) s) basisCost 0 := by
  have ht := index_work ↥s
  rw [Fintype.card_coe,Auto.feeSet] at ht
  refine pay (a:=2) (fun _ => Names.index ↥s) (Names.index_val _) ht rfl (by omega) ?_ (by decide)
  intro t he
  unfold keys
  rw [← he]
  exact FF'.label (view:=id) (labelOf s t)

end Rank2.OnlineThin


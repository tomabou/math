import Rank2.Large.Order
import Rank2.Large.SetOps
import Rank2.Large.Registry
import Rank2.Large.Gather
import Rank2.Large.Deliver

/-! A full mask scan identifies the new rows. The cost of installing
them depends on the actual number of changes, with the charge for
materializations expressed as a telescoping difference. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Residual
open Matrix Run Code Cache Finset

variable {E I K : Type} [Field K] [DecidableEq K] [Fintype E] [Online.Address E] [Fintype I] [Online.Address I]
  [DecidableEq E] [DecidableEq I]
  {s b N t H : ℕ} {g : Gauge K} {A : Matrix E I K} {J : Finset E}
  {V : Submodule K (E → K)} {P : Matrix E E K}
  {m : MM.Product E I (Fin s)} {T : Cache.Data E I K s}

def appendRaw (m : MM.Product E I (Fin s)) :
    List I → Finset E → Flow (Tape E I s) (Tape E I s) (Finset E)
  | [],J => .ret J
  | u::l,J => (add m J univ u).bind fun r => appendRaw m l (gain J r)

omit [Online.Address I] in
theorem appendRaw_spec (hl : Limits m g A N b t H) (hf : Holds g N b A P J V T)
    (l : List I) :
    ∃ P' J' T', J ⊆ J' ∧ Holds g N b A P' J' (V ⊔ space A l.toFinset) T' ∧
      Flow.Holds (appendRaw m l J) (height g) T.tape T'.tape J'
        (l.length*directCost N s + bill s N t J.card J'.card) (peak N H b) := by
  induction l generalizing P J V T with
  | nil =>
    refine ⟨P,J,T,fun _ h => h,by simpa [space] using hf,?_⟩
    rw [appendRaw]
    exact Flow.Holds.weaken (Flow.ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)
  | cons u l ih =>
    obtain ⟨r,T₁,h₁,_,_,hw₁⟩ := add_spec hl hf u (seen_all _)
    obtain ⟨P₂,J₂,T₂,hJ₂,h₂,hw₂⟩ := ih h₁
    rw [appendRaw,List.toFinset_cons,space_insert,sup_comm _ (K ∙ _),← sup_assoc]
    refine ⟨P₂,J₂,T₂,(gain_mono _ _).trans hJ₂,h₂,Flow.Holds.weaken
      (Flow.Holds.bind hw₁ hw₂) ?_ (by omega)⟩
    have hq := bill_join (card_le_card (gain_mono J r)) (card_le_card hJ₂) s N t
    rw [List.length_cons,Nat.succ_mul]
    omega

def augment (m : MM.Product E I (Fin s)) (S D : Finset I) (J : Finset E) :
    Flow (Tape E I s) (Tape E I s) (Finset E) :=
  (PutMask.difference D S).bind fun l => appendRaw m l J

theorem augment_spec (hl : Limits m g A N b t H)
    {S D : Finset I} (hf : Holds g N b A P J (V ⊔ space A S) T) (hs : S ⊆ D) :
    ∃ P' J' T', J ⊆ J' ∧ Holds g N b A P' J' (V ⊔ space A D) T' ∧
      Flow.Holds (augment m S D J) (height g) T.tape T'.tape J'
        (22*N + (D.card-S.card)*directCost N s + bill s N t J.card J'.card)
        (peak N H b) := by
  obtain ⟨P',J',T',hJ,hf',hr⟩ := appendRaw_spec hl hf (Flow.orderedPart (D \ S))
  rw [Flow.orderedPart_finset,sup_assoc,← space_union,union_sdiff_of_subset hs] at hf'
  rw [Flow.orderedPart_length,card_sdiff_of_subset hs] at hr
  have h₀ := PutMask.difference_ok D S (height g) T.tape
  have := hl.cols
  exact ⟨P',J',T',hJ,hf',Flow.Holds.weaken (Flow.Holds.bind h₀ hr)
    (by omega) (by omega)⟩

end Rank2.Large.Residual

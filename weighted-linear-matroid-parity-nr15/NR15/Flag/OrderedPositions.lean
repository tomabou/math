import NR15.Flag.OrderedLedger

/-! Normalizing the proof-level output rank into a concrete reverse
index. The rank zero slot is the explicit optional unit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I V A : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [AddCommGroup V] [Module F V]
  {h : I → I} {ρ : I → ℕ} {w : Sequence I F}
  {R : Menu I F} {rel : A → A → Prop} {raw : A → V}
  {embed : (I → F) →ₗ[F] V} {encode : A → Finset I}
  {x : Dual F V} {i j : Fin w.length}


def sequence (e : ∀ i, i ∈ kept embed w) :
    Fin w.length ≃ Index embed w where
  toFun i := ⟨i,e i⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem place_sequence (e : ∀ i, i ∈ kept embed w) :
    aboveRank (rank embed w) ∘ Equiv.optionCongr (sequence e) = place w.length := by
  funext j
  cases j with
  | none => rfl
  | some i =>
    have u : (univ.filter (fun j : Index embed w => i < j.val)) =
        (Ioi i).map (sequence e).toEmbedding := by
      ext ⟨j,g⟩
      rw [mem_filter,mem_map]
      exact ⟨fun t => ⟨j,mem_Ioi.mpr t.2,rfl⟩,by
        rintro ⟨a,b,c⟩
        have z : a = j := congrArg Subtype.val c
        exact ⟨mem_univ _,(mem_Ioi.mp b).trans_eq z⟩⟩
    change (univ.filter (fun j : Index embed w => i < j.val)).card+1 = w.length-i.val
    rw [u,card_map,Fin.card_Ioi]
    omega

variable {N L D : Type} [Fintype N] [DecidableEq N] [DecidableEq L]
  {Q : NR53.Wedge.Recover.Tagged F N L} {j : N}
  {f : Fin w.length → N → F} {l : Index embed w → Finset L}

theorem ledger (e : ∀ i, i ∈ kept embed w)
    (a : Box Q j none (extra 0 (f ∘ Subtype.val)) (extra ∅ l)
      (aboveRank (rank embed w))) :
    Box Q j none (extra 0 f) (extra ∅ (l ∘ sequence e)) (place w.length) := by
  have h := a.reindex (Equiv.optionCongr (sequence e)) (o:=none) rfl
  have t : extra 0 (f ∘ Subtype.val) ∘ Equiv.optionCongr (sequence e) = extra 0 f := by
    funext i; cases i <;> rfl
  have g : extra ∅ l ∘ Equiv.optionCongr (sequence e) = extra ∅ (l ∘ sequence e) := by
    funext i; cases i <;> rfl
  rwa [place_sequence,t,g] at h

end NR15.Flag.Ordered.TF

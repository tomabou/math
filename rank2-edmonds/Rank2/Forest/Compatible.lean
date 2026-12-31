import Rank2.Forest.Station

/-! Old edges and both kinds of certificates only inspect entries
between already active points. They require no recomputation after
enlarging the restriction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit

variable {m p : ℕ} {K J : Type} [Field K] {D B : Support m}
    {C C' : Mid m K} {R R' : Matrix (Line m) J K} {b b' : Right m K}
    {i j : Fin m}

structure Same (D : Support m) (C C' : Mid m K) (R R' : Matrix (Line m) J K) : Prop where
  core : ∀ i j, D i = true → D j = true → block C' i j = block C i j
  right : ∀ i, D i = true → ∀ a c, R' (i,a) c = R (i,a) c

namespace Same
variable (h : Same D C C' R R') (U : Tree B)

omit [Field K] in
include h in
theorem subset (he : Inside B D) : Same B C C' R R' :=
  ⟨fun i j hi hj => h.core _ _ (he i hi) (he j hj),fun i hi => h.right _ (he i hi)⟩

omit [Field K] in
include h in
theorem col_eq (c : J) (hi : D i = true) : col (actual R' c) i = col (actual R c) i :=
  Matrix.ext fun a _ => h.right i hi a c

include h in
theorem probe_eq [Fintype J] (v : Matrix J Unit K) (hi : D i = true) :
    col (R'*v) i = col (R*v) i := by
  ext j u
  simp only [col_apply,Matrix.mul_apply,h.right _ hi]

include h in
theorem orientation (hb : ∀ i, D i = true → col b' i = col b i)
    (hi : D i = true) (hj : D j = true) : orient C' b' i j = orient C b i j := by
  rw [orient,hb i hi,hb j hj,h.core _ _ hi hj]
  rfl

include h in
theorem oriented (hb : ∀ i, D i = true → col b' i = col b i)
    (he : Inside B D) (ho : U.Oriented C b) : U.Oriented C' b' := by
  intro i hi hn
  have h₁ := he _ (U.stays i hi)
  have h₂ := he _ hi
  rw [h.orientation hb h₁ h₂,h.orientation hb h₂ h₁]
  exact ho _ hi hn

include h in
theorem predicted (hb : ∀ i, D i = true → col b' i = col b i)
    (he : Inside B D) (hi : B i = true) : row (U.predicted C' b') i = row (U.predicted C b) i := by
  have hw : U.weight C' b' i = U.weight C b i := by
    refine U.descend (P := fun j => U.weight C' b' j = U.weight C b j) (by simp) ?_ _ hi
    intro j hj hn ih
    rw [U.weight_step _ _ hj hn,U.weight_step C b hj hn,ih,Tree.ratio,Tree.ratio,
      h.orientation hb (he _ (U.stays _ hj)) (he _ hj),
      h.orientation hb (he _ hj) (he _ (U.stays _ hj))]
  rw [U.predicted_row _ _ hi,U.predicted_row C b hi,hw,hb _ (he _ hi)]

include h in
theorem tag (hb : ∀ i, D i = true → col b' i = col b i)
    (he : Inside B D) (hi : B i = true) (hj : B j = true) (u : Tag) :
    Tag.coeff (U.predicted C' b') C' b' i j u = Tag.coeff (U.predicted C b) C b i j u := by
  cases u <;> simp only [Tag.coeff,Internal.direct,hit,triple,quadruple,mixed,cubic,quartic,
    h.predicted U hb he hi,h.predicted U hb he hj,hb _ (he _ hi),hb _ (he _ hj),
    h.core _ _ (he _ hi) (he _ hj),h.core _ _ (he _ hj) (he _ hi),
    h.core _ _ (he _ hi) (he _ hi),h.core _ _ (he _ hj) (he _ hj)]

include h in
theorem out (hi : D i = true) (hj : D j = true) (c d : J) (mode : Bool) :
    (outward c d i j mode).value (Stamp.core C' R').read =
      (outward c d i j mode).value (Stamp.core C R).read := by
  cases mode <;> simp only [outward_a,outward_b,
    show ∀ a, Duo.probe (Stamp.core C' R') a = actual R' a from fun _ => rfl,
    show ∀ a, Duo.probe (Stamp.core C R) a = actual R a from fun _ => rfl,
    show (Stamp.core C' R').C = C' from rfl,show (Stamp.core C R).C = C from rfl,
    h.col_eq c hi,h.col_eq d hj,h.core _ _ hi hj,h.core _ _ hj hj]

include h in
theorem seal_ok (he : Inside B D) (s : Seal B J)
    (hs : Stamp.Valid (D := D) C R (.inner s)) :
    Stamp.Valid (D := D) C' R' (.inner s) := by
  cases s with
  | two p q c d hp hq =>
    simp only [Stamp.Valid,Seal.guards,clear_cons,Test.value_single,id_eq,minor_value,
      minor2] at hs ⊢
    change R' p c * R' q d - R' p d * R' q c ≠ 0 ∧ _
    exact ⟨by rw [h.right _ (he _ hp) _ c,h.right _ (he _ hq) _ d,
        h.right _ (he _ hp) _ d,h.right _ (he _ hq) _ c]; exact hs.1,by simp⟩
  | self i c d hi =>
    simp only [Stamp.Valid,Seal.guards,clear_cons,Test.value_single,id_eq] at hs ⊢
    rw [h.out (he i hi) (he i hi)]
    exact ⟨hs.1,by simp⟩
  | locked W V c a i j u hw hi hj =>
    simp only [Stamp.Valid,Seal.guards,clear_cons,id_eq,tie_iff] at hs ⊢
    have ht : Inside W D := fun _ hv => he _ (hw _ hv)
    have hb (i : Fin m) (hi : D i = true) := h.col_eq c hi
    have h₀ := hs.2.2
    have h₁ : V.Oriented (Stamp.core C' R').C (Duo.probe (Stamp.core C' R') c) :=
      h.oriented V hb ht h₀
    refine ⟨?_,?_,h₁⟩
    · rw [bad_iff _ _ h₁ hi hj]
      have hz := (bad_iff _ _ h₀ hi hj).mp hs.1
      exact (h.tag V hb ht hi hj u).trans_ne hz
    · intro k hk
      exact (h.right _ (ht _ hk) (a k) c).trans_ne (hs.2.1 k hk)

include h in
theorem stamp (he : Inside B D) (s : Stamp D B J) (hs : Stamp.Valid C R s) :
    Stamp.Valid C' R' s := by
  cases s with
  | free => trivial
  | inner s => exact h.seal_ok he s hs
  | outer i j c d mode hi hj hn => exact (h.out (he _ hi) hj c d mode).trans_ne hs

end Same

theorem Memory.Compatible.extend {Y : Memory m p} {v : Probe p K}
    {R R' : EntryTable m p K} (h : Y.Compatible C R v)
    (he : Same Y.forest.active C C' R R') : Y.Compatible C' R' v := by
  have hp (i : Fin m) (hi : Y.forest.active i = true) := he.probe_eq v hi
  exact ⟨fun i hi => (hp i hi).trans_ne (h.live i hi),
    fun i => he.oriented _ hp (Y.cover.inside i) (h.edges i),
    fun i => he.stamp (Y.cover.inside i) _ (h.kept i)⟩

end Rank2.Forest

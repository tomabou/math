import Rank2.Large.BaseChart

/-! Advancing an inner trial and certifying a rank bound at a generic
displacement over an extension field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Transfer Elim
variable {I J T K F : Type} [Field K] [Field F] [Fintype I] [Fintype J] [Fintype T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  {L : Matrix I T K} {R : Matrix T J K} {S C X U V : Matrix T T K}
  {Q : Matrix J I K} {M : Matrix I I K} {N : Matrix J J K}
  {W : Finset T} {Y : Finset I} {Z : Finset J} {k : ℕ}

def window (Y : Finset I) (Z : Finset J) (A : Matrix I J K) :=
  axes K Y * A * (axes K Z)ᵀ

def raise (Y : Finset I) (Z : Finset J) (q : Matrix Z Y K) :=
  (axes K Z)ᵀ * q * axes K Y

omit [Fintype I] [Fintype J] [DecidableEq T] [Fintype T] in
theorem raise_map (f : K →+* F) (Y : Finset I) (Z : Finset J) (q : Matrix Z Y K) :
    (raise Y Z q).map f = raise Y Z (q.map f) := by
  simp only [raise,Matrix.map_mul,Matrix.transpose_map,axes_map]

omit [DecidableEq T] in
theorem window_rank (hw : Supported W S) (hm : Chart M Y (space L W))
    (hn : Chart N Z (space Rᵀ W)) :
    (window Y Z (L*S*R)).rank = (L*S*R).rank :=
  seen_both (hm.seen.smaller (hw.range L R)) (hn.seen.smaller (hw.rows L R))

omit [DecidableEq T] in
theorem window_pivot (hw : Supported W S) (hm : Chart M Y (space L W))
    (hn : Chart N Z (space Rᵀ W)) {q : Matrix Z Y K}
    (hp : Pivot (window Y Z (L*S*R)) k q) :
    let P := raise Y Z q
    (L*S*R)*P*(L*S*R) = L*S*R ∧ P*(L*S*R)*P = P ∧ (L*S*R).rank = k := by
  refine ⟨seen_lift (hm.seen.smaller (hw.range L R)) (hn.seen.smaller (hw.rows L R))
    hp.exact,?_,(window_rank hw hm hn).symm.trans hp.rank⟩
  simpa only [raise,window,Matrix.mul_assoc] using
    congrArg (fun P => raise Y Z P) hp.reflexive

omit [DecidableEq I] [DecidableEq J] in
theorem trial_increment (hw : Supported W S) (hs : Resolves C X S)
    (hm : Chart M Y (space L W)) (hn : Chart N Z (space Rᵀ W))
    (hf : (L*S*R)*Q*(L*S*R) = L*S*R) (hq : Q*(L*S*R)*Q = Q)
    (hr : regular (advance C S) V) (ht : regular (inner C S L R Q) V)
    (hnz : (M*L)*res (inner C S L R Q) V*(R*Nᵀ) ≠ 0) :
    regular C (X+V) ∧ (L*S*R).rank < (L*res C (X+V)*R).rank := by
  obtain ⟨hs',he⟩ := retained_gain hs (of_regular hr) (of_regular ht) hf hq
  refine ⟨hs'.regular,?_⟩
  rw [hs'.res_eq,he]
  exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero fun h =>
    projected_nonzero (Q := Q) (C := C) hw hm hn hnz ((rank_zero_iff _).mp h))

omit [DecidableEq I] [DecidableEq J] in
theorem trial_bound (hw : Supported W S) (hs : Resolves C X S)
    (hm : Chart M Y (space L W)) (hn : Chart N Z (space Rᵀ W))
    (hf : (L*S*R)*Q*(L*S*R) = L*S*R) (hq : Q*(L*S*R)*Q = Q)
    (hr : regular (advance C S) V) (ht : regular (inner C S L R Q) V) :
    regular C (X+V) ∧
    (L*res C (X+V)*R).rank ≤ (L*S*R).rank +
      ((M*L)*res (inner C S L R Q) V*(R*Nᵀ)).rank + 2*W.card := by
  obtain ⟨hs',he⟩ := retained_gain hs (of_regular hr) (of_regular ht) hf hq
  refine ⟨hs'.regular,?_⟩
  rw [hs'.res_eq,he,Nat.add_assoc]
  exact Nat.add_le_add_left (projected_bound (Q := Q) (C := C) hw hm hn) _

omit [DecidableEq T] [DecidableEq I] [DecidableEq J] in
theorem inner_map (f : K →+* F) :
    (inner C S L R Q).map f =
      inner (C.map f) (S.map f) (L.map f) (R.map f) (Q.map f) := by
  simp only [inner,advance,moveL,moveR, Matrix.map_add _ (map_add _),
    Matrix.map_sub _ (map_sub _),Matrix.map_mul]

omit [DecidableEq T] in
theorem advance_map (f : K →+* F) :
    (advance C S).map f = advance (C.map f) (S.map f) := by
  simp only [advance, Matrix.map_add _ (map_add _),Matrix.map_mul]

set_option maxHeartbeats 600000 in
theorem extension_bound (f : K →+* F) (hw : Supported W S) (hs : Resolves C X S)
    (hm : Chart M Y (space L W)) (hn : Chart N Z (space Rᵀ W))
    (hf : (L*S*R)*Q*(L*S*R) = L*S*R) (hq : Q*(L*S*R)*Q = Q)
    {Δ : Matrix T T F} (hr : regular ((advance C S).map f) Δ)
    (ht : regular ((inner C S L R Q).map f) Δ) :
    regular (C.map f) (X.map f+Δ) ∧
    ((L.map f)*res (C.map f) (X.map f+Δ)*(R.map f)).rank ≤ (L*S*R).rank +
      ((M*L).map f*res ((inner C S L R Q).map f) Δ*(R*Nᵀ).map f).rank + 2*W.card := by
  have hf' := congrArg (fun A => A.map f) hf
  have hq' := congrArg (fun A => A.map f) hq
  have hn' := hn.base f
  rw [Matrix.transpose_map] at hn'
  rw [advance_map] at hr
  rw [inner_map] at ht
  simp only [Matrix.map_mul] at hf' hq'
  rw [← Rank2.rank_map (L*S*R) f,inner_map]
  simp only [Matrix.map_mul,Matrix.transpose_map]
  exact trial_bound (supported_map hw f) (resolves_map hs f) (hm.base f) hn' hf' hq' hr ht

end Rank2.Large

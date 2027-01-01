module

public import Delta.Main

/-!
# Keeping both projection witnesses

The core theorem is proved independently of this reduction.
One extra index is enough, independently of the
two private dimensions. In characteristic two the identity padding also
works when the input diagonal is nonzero.
-/

@[expose] public section
namespace Delta.Projection
open Matrix Finset Sum
open scoped symmDiff
noncomputable section

variable {F : Type*} [Field F] {E X Y I J : Type}
variable [DecidableEq I] [DecidableEq J]

/-- With the first two indices removed, the Schur complement of the
ordered sign matrix is unchanged. Use a determinant-one row operation. -/
private theorem peel (D : Matrix I I F) [Fintype I] :
    (fromBlocks (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) F)
      (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => -1) D).det = D.det := by
  let A : Matrix (Fin 2) (Fin 2) F := !![0, 1; -1, 0]
  let B : Matrix (Fin 2) I F := Matrix.of fun _ _ => 1
  let C : Matrix I (Fin 2) F := Matrix.of fun _ _ => -1
  let Q : Matrix I (Fin 2) F := Matrix.of fun _ j => if j = 0 then 1 else -1
  have h₁ : Q*A + C = 0 := by
    ext i j
    fin_cases j <;> simp [Q,A,C,Matrix.mul_apply,Fin.sum_univ_two]
  have h₂ : Q*B = 0 := by
    ext i j
    simp [Q,B,Matrix.mul_apply,Fin.sum_univ_two]
  have h₃ : A.det = 1 := by simp [A,det_fin_two]
  have eq : fromBlocks 1 0 Q 1 * fromBlocks A B C D = fromBlocks A B 0 D := by
    simp [fromBlocks_multiply,h₁,h₂]
  have g := congrArg Matrix.det eq
  rw [det_mul,det_fromBlocks_zero₁₂,det_one,det_one,one_mul,one_mul,det_fromBlocks_zero₂₁,
    h₃,one_mul] at g
  exact g

def signs (f : I → ℕ) (c : F) : Matrix I I F :=
  Matrix.of fun i j => if f i < f j then 1 else if f j < f i then c else 0

private theorem signs_det (f : I → ℕ) (hf : Function.Injective f) (s : Finset I)
    (he : s.card % 2 = 0) : (principal (signs f (-1 : F)) s).det = 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s = ∅
    · subst s; exact det_isEmpty
    have hn := card_pos.mpr (ne_empty_iff_nonempty.mp hs)
    obtain ⟨i,hi,hmini⟩ := exists_min_image s f (card_pos.mp hn)
    have hi' := card_erase_of_mem hi
    obtain ⟨j,hj,hminj⟩ := exists_min_image (s.erase i) f (card_pos.mp (by omega))
    have hj' := card_erase_of_mem hj
    have ⟨hne,hjs⟩ := mem_erase.mp hj
    let t := (s.erase i).erase j
    have ht : t ⊂ s := (erase_ssubset hj).trans (erase_ssubset hi)
    have hdet := ih t ht (by unfold t; omega)
    have hij : f i < f j := (hmini j hjs).lt_of_ne (fun h => hne (hf h.symm))
    have hlt (k : t) : f j < f k := by
      obtain ⟨h,hk⟩ := mem_erase.mp k.property
      exact (hminj k hk).lt_of_ne (fun e => h (hf e.symm))
    let g : (Fin 2 ⊕ ↥t) → ↥s := Sum.elim
      (fun k => if k = 0 then ⟨i,hi⟩ else ⟨j,hjs⟩)
      (fun k => ⟨k,ht.1 k.property⟩)
    have hg : Function.Surjective g := by
      rintro ⟨k,hk⟩
      by_cases hki : k = i
      · subst k; exact ⟨inl 0,rfl⟩
      by_cases hkj : k = j
      · subst k; exact ⟨inl 1,rfl⟩
      exact ⟨inr ⟨k,mem_erase.mpr ⟨hkj,mem_erase.mpr ⟨hki,hk⟩⟩⟩,rfl⟩
    let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨hg, by simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,t]; omega⟩)
    have hmat : (principal (signs f (-1 : F)) s).submatrix e e =
        fromBlocks (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) F)
          (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => -1)
          (principal (signs f (-1 : F)) t) := by
      ext (a|a) (b|b)
      · fin_cases a <;> fin_cases b <;>
          simp [principal,signs,e,g,hij,not_lt_of_ge hij.le]
      · have h := hlt b
        fin_cases a <;> simp [principal,signs,e,g,h,hij.trans h]
      · have h := hlt a
        fin_cases b <;> simp [principal,signs,e,g,h,hij.trans h,not_lt_of_ge h.le,
          not_lt_of_ge (hij.trans h).le]
      · rfl
    rw [← det_submatrix_equiv_self e,hmat,peel,hdet]

private theorem even_of_regular (hF : (1 : F) ≠ -1)
    (A : Matrix I I F) (ha : Aᵀ = -A) (s : Finset I)
    (h : (principal A s).det ≠ 0) : s.card % 2 = 0 := by
  by_contra ho
  have ho' := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp ho)
  have hs : (principal A s)ᵀ = -principal A s := by
    unfold principal; rw [transpose_submatrix,ha]; rfl
  have heq := congrArg Matrix.det hs
  rw [det_transpose,det_neg,Fintype.card_coe,ho'.neg_one_pow] at heq
  exact hF (mul_right_cancel₀ h ((one_mul _).trans heq))

private theorem parity (s t : Finset I) : (s ∆ t).card % 2 = (s.card + t.card) % 2 := by
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    exact fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [symmDiff_def,card_union_of_disjoint hd]
  have h := card_sdiff_add_card_inter s t
  have k := card_sdiff_add_card_inter t s
  rw [inter_comm] at k
  omega

/-- Principal determinants factor across a disjoint sum of supports. -/
private theorem factor (A : Matrix I I F) (B : Matrix J J F) (s : Finset I) (t : Finset J) :
    (principal (fromBlocks A 0 0 B) (s.disjSum t)).det =
      (principal A s).det * (principal B t).det := by
  let g : (↥s ⊕ ↥t) → ↥(s.disjSum t) :=
    Sum.elim (fun i => ⟨inl i, inl_mem_disjSum.mpr i.property⟩)
      (fun j => ⟨inr j, inr_mem_disjSum.mpr j.property⟩)
  have hg : Function.Surjective g := by
    rintro ⟨i|j,h⟩
    · exact ⟨inl ⟨i,inl_mem_disjSum.mp h⟩,rfl⟩
    · exact ⟨inr ⟨j,inr_mem_disjSum.mp h⟩,rfl⟩
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨hg,by simp [card_disjSum]⟩)
  have hmat : (principal (fromBlocks A 0 0 B) (s.disjSum t)).submatrix e e =
      fromBlocks (principal A s) 0 0 (principal B t) := by
    ext (i|i) (j|j) <;> rfl
  rw [← det_submatrix_equiv_self e,hmat,det_fromBlocks_zero₂₁]

private theorem split_diff (s u : Finset I) (t v : Finset J) :
    (s.disjSum t) ∆ (u.disjSum v) = (s ∆ u).disjSum (t ∆ v) := by
  ext (i|j) <;> simp [mem_symmDiff]

private theorem reindex_det (A : Matrix J J F) (e : I ≃ J) (s : Finset I) :
    (principal (A.submatrix e e) s).det =
      (principal A (s.map e.toEmbedding)).det := by
  rw [← det_submatrix_equiv_self (Finset.equivMap e.toEmbedding s)]
  rfl

/-- The scalar used by the lower triangle is computed once. -/
abbrev Minus (F : Type*) [Field F] := {z : F // z = -1}

variable [DecidableEq F]

def pad [Fintype I] (c : Minus F) : Matrix I I F :=
  if (1 : F) = -1 then 1 else signs (fun i => (Fintype.equivFin I i).val) c.val

theorem pad_skew [Fintype I] (c : Minus F) : (pad (I := I) c)ᵀ = -pad c := by
  obtain ⟨c,rfl⟩ := c
  by_cases hF : (1 : F) = -1
  · simp only [pad,ite_eq_left hF,transpose_one]
    ext i j
    by_cases h : i = j
    · subst j; simpa only [Matrix.neg_apply,one_apply_eq] using hF
    · simp only [Matrix.neg_apply,one_apply_ne h,neg_zero]
  ext i j
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I j) with h | h | h
  · simp [pad,hF,signs,h,not_lt_of_ge h.le]
  · simp [pad,hF,signs,h]
  · simp [pad,hF,signs,h,not_lt_of_ge h.le]

theorem pad_regular [Fintype I] (c : Minus F) (s : Finset I)
    (he : (1 : F) ≠ -1 → s.card % 2 = 0) : (principal (pad c) s).det ≠ 0 := by
  obtain ⟨c,rfl⟩ := c
  by_cases hF : (1 : F) = -1
  · have heq : principal (pad (I := I) (F := F) ⟨-1,rfl⟩) s = 1 := by
      ext i j
      simp only [pad,ite_eq_left hF,principal,submatrix_apply,Matrix.one_apply,Subtype.ext_iff]
    rw [heq,det_one]
    exact one_ne_zero
  simp only [pad,hF,↓reduceIte]
  rw [signs_det _ (fun i j h => (Fintype.equivFin I).injective (Fin.ext h)) _ (he hF)]
  exact one_ne_zero

/-- Ordinary projected input. The two private sets need not have the
same size. Only the common public coordinates carry weights. -/
structure Instance (E X Y : Type) (F : Type*) [Field F] where
  A : Matrix (E ⊕ X) (E ⊕ X) F
  B : Matrix (E ⊕ Y) (E ⊕ Y) F
  S : Finset (E ⊕ X)
  T : Finset (E ⊕ Y)
  w : E → ℤ
  skewA : Aᵀ = -A
  skewB : Bᵀ = -B

abbrev Ground (E X Y : Type) := (E ⊕ X) ⊕ (Y ⊕ Unit)

def merge (Z : Finset E) (U : Finset X) (V : Finset Y) (H : Finset Unit) :
    Finset (Ground E X Y) := (Z.disjSum U).disjSum (V.disjSum H)

def swap (E X Y : Type) := Equiv.sumSumSumComm E X Y Unit

private theorem swapped (Z : Finset E) (U : Finset X) (V : Finset Y) (H : Finset Unit)
    (s : Finset (Ground E Y X)) [DecidableEq E] [DecidableEq X] [DecidableEq Y] :
    ((merge Z U V H) ∆ (s.map (swap E X Y).symm.toEmbedding)).map
      (swap E X Y).toEmbedding = merge Z V U H ∆ s := by
  ext ((i|j)|(k|b)) <;> rw [mem_map_equiv,mem_symmDiff,mem_map_equiv,
    Equiv.symm_symm,Equiv.apply_symm_apply,mem_symmDiff] <;>
    simp [merge,swap,Equiv.sumSumSumComm]

def bit (b : Bool) : Finset Unit := if b then {()} else ∅
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)
private theorem bit_card (n : ℕ) : (bit (oddBit n)).card = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [bit,oddBit,h]

private theorem side_eq [Fintype J] (A : Matrix I I F) (s u : Finset I)
    (V : Finset J) (H : Finset Unit) (b : Bool) (c : Minus F) :
    (principal (fromBlocks A 0 0 (pad c))
      ((s.disjSum (V.disjSum H)) ∆ (u.disjSum ((∅ : Finset J).disjSum (bit b))))).det =
      (principal A (s ∆ u)).det * (principal (pad c) (V.disjSum (H ∆ bit b))).det := by
  rw [split_diff,split_diff,show V ∆ ∅ = V by ext; simp [mem_symmDiff],factor]

private theorem other_regular [Fintype J] (A : Matrix I I F) (hA : Aᵀ = -A)
    (s u : Finset I) (V : Finset J) (c : Minus F) (h : (principal A (s ∆ u)).det ≠ 0) :
    (principal (pad c)
      (V.disjSum ((bit (oddBit (s.card + V.card))) ∆ bit (oddBit u.card)))).det ≠ 0 := by
  apply pad_regular
  intro hF
  have hr := even_of_regular hF A hA _ h
  rw [parity] at hr
  rw [card_disjSum,Nat.add_mod,parity,bit_card,bit_card]
  omega

namespace Instance
variable [DecidableEq E] [DecidableEq X] [DecidableEq Y]
variable (P : Instance E X Y F)

def Feas (Z : Finset E) (U : Finset X) (V : Finset Y) : Prop :=
  (principal P.A ((Z.disjSum U) ∆ P.S)).det ≠ 0 ∧
  (principal P.B ((Z.disjSum V) ∆ P.T)).det ≠ 0

def score (Z : Finset E) : ℤ := ∑ i ∈ Z, P.w i

def Good (W : Finset (Ground E X Y)) :=
  P.Feas W.toLeft.toLeft W.toLeft.toRight W.toRight.toLeft

def Success : Reply (Ground E X Y) → Prop
  | none => ¬ ∃ Z U V, P.Feas Z U V
  | some W => P.Good W ∧ ∀ Z U V, P.Feas Z U V → P.score Z ≤ P.score W.toLeft.toLeft

variable [Fintype X] [Fintype Y]

/-- A static view of the input cells. Each entry aliases one input cell,
a computed scalar, one or zero. The two parity bits are supplied by the scan. -/
abbrev view (c : Minus F) (a b : Bool) : Input (Ground E X Y) F where
  A := fromBlocks P.A 0 0 (pad c)
  B := (fromBlocks P.B 0 0 (pad c)).submatrix (swap E X Y) (swap E X Y)
  S := P.S.disjSum ((∅ : Finset Y).disjSum (bit a))
  T := (P.T.disjSum ((∅ : Finset X).disjSum (bit b))).map (swap E X Y).symm.toEmbedding
  w := Sum.elim (Sum.elim P.w (fun _ => 0)) (fun _ => 0)
  skewA := by rw [fromBlocks_transpose,P.skewA,pad_skew,fromBlocks_neg]; simp
  skewB := by
    have he : (fromBlocks P.B 0 0 (pad (I := X ⊕ Unit) c))ᵀ =
        -fromBlocks P.B 0 0 (pad (I := X ⊕ Unit) c) := by
      rw [fromBlocks_transpose,P.skewB,pad_skew,fromBlocks_neg]; simp
    rw [transpose_submatrix,he]; rfl

abbrev reduce (c : Minus F) := P.view c (oddBit P.S.card) (oddBit P.T.card)

private theorem merged (c : Minus F) (Z : Finset E) (U : Finset X) (V : Finset Y)
    (H : Finset Unit) :
    (P.reduce c).Feas (merge Z U V H) ↔
      ((principal P.A ((Z.disjSum U) ∆ P.S)).det ≠ 0 ∧
       (principal (pad c) (V.disjSum (H ∆ bit (oddBit P.S.card)))).det ≠ 0) ∧
      ((principal P.B ((Z.disjSum V) ∆ P.T)).det ≠ 0 ∧
       (principal (pad c) (U.disjSum (H ∆ bit (oddBit P.T.card)))).det ≠ 0) := by
  refine and_congr ?_ ?_
  · have h := side_eq P.A (Z.disjSum U) P.S V H (oddBit P.S.card) c
    exact (iff_of_eq (congrArg (fun z => z ≠ 0) h)).trans mul_ne_zero_iff
  · let S := P.T.disjSum ((∅ : Finset X).disjSum (bit (oddBit P.T.card)))
    let e := swap E X Y
    have h := reindex_det (fromBlocks P.B 0 0 (pad (I := X ⊕ Unit) c)) e
      (merge Z U V H ∆ S.map e.symm.toEmbedding)
    unfold e at h
    rw [swapped] at h
    have he := h.trans (side_eq P.B (Z.disjSum V) P.T U H (oddBit P.T.card) c)
    exact (iff_of_eq (congrArg (fun z => z ≠ 0) he)).trans mul_ne_zero_iff

theorem sound (c : Minus F) (W : Finset (Ground E X Y))
    (h : (P.reduce c).Feas W) : P.Good W := by
  let Z := W.toLeft.toLeft
  let U := W.toLeft.toRight
  let V := W.toRight.toLeft
  let H := W.toRight.toRight
  have hm : merge Z U V H = W := by
    simp only [merge,Z,U,V,H,toLeft_disjSum_toRight]
  rw [← hm,P.merged] at h
  exact ⟨h.1.1,h.2.1⟩

/-- Every feasible triple extends, using the parity of its total size.
The extra bit carries no weight. -/
theorem lift (c : Minus F) {Z : Finset E} {U : Finset X} {V : Finset Y}
    (h : P.Feas Z U V) :
    (P.reduce c).Feas (merge Z U V (bit (oddBit (Z.card + U.card + V.card)))) := by
  rw [P.merged]
  constructor
  · have g := other_regular P.A P.skewA (Z.disjSum U) P.S V c h.1
    rw [card_disjSum] at g
    exact ⟨h.1,g⟩
  · have g := other_regular P.B P.skewB (Z.disjSum V) P.T U c h.2
    rw [card_disjSum,add_right_comm Z.card V.card U.card] at g
    exact ⟨h.2,g⟩

omit [DecidableEq E] in
theorem reduce_score (c : Minus F) (W : Finset (Ground E X Y)) :
    (P.reduce c).score W = P.score W.toLeft.toLeft := by
  have he : (W.toLeft.toLeft.disjSum W.toLeft.toRight).disjSum W.toRight = W := by
    simp only [toLeft_disjSum_toRight]
  unfold Input.score
  conv_lhs => rw [← he]
  simp [sum_disjSum,score]

variable [Fintype E]
omit [DecidableEq E] in
theorem reduce_size (c : Minus F) :
    (P.reduce c).size = Fintype.card (Ground E X Y) + ∑ i, (P.w i).natAbs := by
  simp [Input.size,Input.rho,Fintype.sum_sum_type]

omit [Fintype E] in
theorem success (c : Minus F) {o : Reply (Ground E X Y)}
    (h : (P.reduce c).Success o) : P.Success o := by
  cases o with
  | none =>
    change ¬ ∃ W, (P.reduce c).Feas W at h
    rintro ⟨Z,U,V,hf⟩
    exact h ⟨_,P.lift c hf⟩
  | some W =>
    change (P.reduce c).Optimal W at h
    refine ⟨P.sound c W h.1,?_⟩
    intro Z U V hf
    have hh := h.2 _ (P.lift c hf)
    rw [P.reduce_score,P.reduce_score] at hh
    simpa only [merge,toLeft_disjSum] using hh

end Instance

/-- Each input bit is read once, compared to the running parity, and
the new bit is written once. The arithmetic remainder is only a specification. -/
def scan (s : Finset I) : List I → Timed Bool
  | [] => Timed.tick false
  | i::is => (Timed.tick (membership s i)).bind fun b => (scan s is).bind fun q =>
      (Timed.tick (decide (b ≠ q))).bind Timed.tick

private theorem scan_spec (s : Finset I) (l : List I) :
    scan s l = ⟨oddBit (l.map (fun i => if i ∈ s then 1 else 0)).sum, 3*l.length + 1⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    let a : ℕ := (l.map (fun i => if i ∈ s then 1 else 0)).sum
    have he : oddBit (1+a) = !oddBit a := by
      rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
        simp [oddBit,Nat.add_mod,h]
    by_cases hi : i ∈ s
    · simp only [scan,ih,Timed.bind,Timed.tick,membership,hi,decide_true,List.map_cons,
        List.sum_cons,List.length_cons,↓reduceIte]
      change Timed.mk (decide (true ≠ oddBit a)) _ = Timed.mk (oddBit (1+a)) _
      rw [he]
      cases oddBit a <;> simp <;> omega
    · simp [scan,ih,Timed.bind,Timed.tick,membership,hi]
      omega

private theorem scan_all [Fintype I] (s : Finset I) :
    scan s univ.toList = ⟨oddBit s.card,3*Fintype.card I+1⟩ := by
  rw [scan_spec,← List.sum_toFinset _ univ.nodup_toList,toList_toFinset,
    length_toList,card_univ,sum_ite_mem,univ_inter]
  simp

/-- The lower-triangular constant is obtained by a scalar subtraction. -/
def minusOne (F : Type*) [Field F] [DecidableEq F] : Timed (Minus F) :=
  let costed := Op.step .sub (fun _ : Unit => (0 : F)) (fun _ => 0) .zero .one
  ⟨⟨costed.value,by simp [costed,Op.step,Source.fetch,Source.get,Timed.tick,Timed.bind]⟩,
    costed.cost⟩

namespace Instance
variable [Fintype E] [Fintype X] [Fintype Y] [DecidableEq E] [DecidableEq X] [DecidableEq Y]
variable (P : Instance E X Y F) {t u : ℕ}

/-- The answer is the disjointly tagged membership array already emitted by
the unprojected program. Its three indicated slices are the public set and
both witnesses. No search for a projection witness follows the call. -/
def run (M : Machine (Ground E X Y) t u) (x : Tape (Ground E X Y) t u) :=
  (minusOne F).bind fun c => (scan P.S univ.toList).bind fun a =>
    (scan P.T univ.toList).bind fun b => M.run (P.view c a b) x

theorem run_eq (M : Machine (Ground E X Y) t u) (x) :
    let z := M.run (P.reduce (minusOne F).value) x
    P.run M x = ⟨z.value, 4 + (3*Fintype.card (E ⊕ X)+1 +
      (3*Fintype.card (E ⊕ Y)+1 + z.cost))⟩ := by
  rw [run]
  simp only [Timed.bind,scan_all]
  rfl

def probability (M : Machine (Ground E X Y) t u) : ℝ :=
  (count (fun x => P.Success (P.run M x).value) : ℝ) / Fintype.card (Tape (Ground E X Y) t u)

structure Solves (M : Machine (Ground E X Y) t u) (c time : ℝ) : Prop where
  sound : ∀ x W, (P.run M x).value = some W → P.Good W
  infeasible : (¬ ∃ Z U V, P.Feas Z U V) → ∀ x, (P.run M x).value = none
  success : 1 - ((Fintype.card (Ground E X Y):ℝ)+1)^(-c) ≤ P.probability M
  worst : ∀ x, ((P.run M x).cost:ℝ) ≤ time

end Instance

/-- A single invocation with one extra coordinate suffices for projected
inputs. The total size in the bound includes both private dimensions.
Only public weights contribute to the absolute-weight sum. -/
theorem weighted_projected_intersection {ω C c : ℝ} (E X Y : Type)
    [Fintype E] [Fintype X] [Fintype Y] [DecidableEq E] [DecidableEq X] [DecidableEq Y]
    (F : Type*) [Field F] [DecidableEq F]
    (hw : 2 ≤ ω) (hC : 0 ≤ C) (mult : MulProgram F ω C) (hc : 0 < c) :
    let m := Fintype.card (Ground E X Y)
    ∃ M : Machine (Ground E X Y) (width m) (repeats m c), ∀ P : Instance E X Y F,
      P.Solves M c (6*(m:ℝ) + bound ω C ⌈c⌉₊ m (m + ∑ i, (P.w i).natAbs)) := by
  intro m
  obtain ⟨M,hM⟩ := weighted_delta_intersection (Ground E X Y) F hw hC mult hc
  refine ⟨M,?_⟩
  intro P
  let k := (minusOne F).value
  have h := hM (P.reduce k)
  have hv (x) : (P.run M x).value = (M.run (P.reduce k) x).value := by
    rw [P.run_eq]
  have sound (x W) (hx : (P.run M x).value = some W) : P.Good W :=
    P.sound k W (h.sound x W ((hv x).symm.trans hx))
  refine ⟨sound,?_,?_,?_⟩
  · intro hi x
    cases he : (P.run M x).value with
    | none => rfl
    | some W => exact (hi ⟨_,_,_,sound x W he⟩).elim
  · apply h.success.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply count_mono
    intro x hx
    rw [hv]
    exact P.success k hx
  · intro x
    have lim := h.worst x
    rw [P.reduce_size] at lim
    have hs : 4 + (3*Fintype.card (E ⊕ X)+1 + (3*Fintype.card (E ⊕ Y)+1)) ≤ 6*m := by
      simp only [m,Fintype.card_sum,Fintype.card_unit]
      omega
    rw [P.run_eq]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    have aux := Nat.cast_le (α := ℝ) |>.mpr hs
    push_cast at aux
    change (4 : ℝ) + (3*Fintype.card (E ⊕ X)+1 +
      (3*Fintype.card (E ⊕ Y)+1 + ((M.run (P.reduce k) x).cost:ℝ))) ≤ _
    rw [← add_assoc,← add_assoc]
    rw [← add_assoc] at aux
    exact add_le_add aux lim

end
end Delta.Projection

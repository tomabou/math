import Rank2.Forest.Grow
import Rank2.Forest.Counting

/-!
# Auxiliary pivots for a row restricted to the complement of a block

After the primary pivots outside the block have tested zero, it suffices
to test any complete column set of the rows whose primary pivots are
inside, with the block itself erased. Completeness does not require
minimality of this secondary set.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Matrix Elim

variable {I J U V T K : Type} [Field K] {B : J → Bool}
    {X : Matrix U J K} {Y : Matrix I J K} {e : I → J}

def Hits [Fintype T] (M : Matrix I J K) (p : T → J) :=
  ∃ D : Matrix T J K, M.submatrix id p * D = M

theorem pivot_hits [Fintype I] [Fintype J] {P : Matrix J I K} {r : ℕ}
    {f : Fin r ↪ I} {q : Fin r ↪ J} (h : Pinned Y P f q) :
    Hits Y q := panel_exact_mirror h
where
  panel_exact_mirror (h : Pinned Y P f q) : Hits Y q := by
    refine ⟨panel q P Y,?_⟩
    rw [panel,← Matrix.mul_assoc,restrict_product q,h.exact]
    intro k hk i j
    rw [h.offRow k hk,mul_zero]

theorem Hits.equal [Fintype I] [Fintype T] {p : T → J} (h : Hits Y p) (hx : Spans Y X) :
    X.submatrix id p = 0 ↔ X = 0 := by
  obtain ⟨D,hd⟩ := h
  obtain ⟨A,rfl⟩ := hx
  constructor
  · intro he
    rw [cols_mul] at he
    rw [← hd,← Matrix.mul_assoc,he,Matrix.zero_mul]
  · intro he; rw [he]; rfl

def cut (B : J → Bool) (X : Matrix U J K) : Matrix U J K :=
  Matrix.of fun i j => if B j then 0 else X i j

@[simp] theorem cut_apply (B : J → Bool) (X : Matrix U J K) (i j) :
    cut B X i j = if B j then 0 else X i j := rfl

theorem cut_zero_iff : cut B X = 0 ↔ ∀ i j, B j = false → X i j = 0 := by
  constructor
  · intro he i j hj
    simpa only [cut_apply,hj,Bool.false_eq_true,↓reduceIte,Matrix.zero_apply] using
      congrArg (fun M => M i j) he
  · intro h
    ext i j
    cases e : B j <;> simp [e,h]

theorem cut_mul [Fintype I] (B : J → Bool) (A : Matrix U I K) (Y : Matrix I J K) :
    cut B (A*Y) = A * cut B Y := by
  ext i j
  cases e : B j <;> simp [e,Matrix.mul_apply]

theorem cut_rows (B : J → Bool) (X : Matrix U J K) (f : V → U) :
    (cut B X).submatrix f id = cut B (X.submatrix f id) := rfl

theorem cut_cols (B : J → Bool) (X : Matrix U J K) (f : V → J) :
    (cut B X).submatrix id f = cut (B ∘ f) (X.submatrix id f) := rfl

theorem cut_add (B : J → Bool) (X Z : Matrix U J K) :
    cut B (X+Z) = cut B X + cut B Z := by
  ext i j
  cases e : B j <;> simp [e]

theorem cut_sub (B : J → Bool) (X Z : Matrix U J K) :
    cut B (X-Z) = cut B X - cut B Z := by
  ext i j
  cases e : B j <;> simp [e]

abbrev InsideRows (B : J → Bool) (e : I → J) := {i // B (e i) = true}

def supplement (B : J → Bool) (e : I → J) (Y : Matrix I J K) :
    Matrix (InsideRows B e) J K :=
  (cut B Y).submatrix Subtype.val id

variable [Fintype I]

def Matches (B : J → Bool) (Y : Matrix I J K) (X : Matrix U J K) :=
  ∃ M, Spans Y M ∧ cut B X = cut B M

theorem Matches.of_spans (B : J → Bool) (h : Spans Y X) : Matches B Y X :=
  ⟨X,h,rfl⟩

theorem Matches.add {Z : Matrix U J K} (h : Matches B Y X) (h' : Matches B Y Z) :
    Matches B Y (X+Z) := by
  obtain ⟨M,hm,he⟩ := h
  obtain ⟨N,hn,hf⟩ := h'
  exact ⟨_,hm.add hn,by rw [cut_add,cut_add,he,hf]⟩

theorem Matches.sub {Z : Matrix U J K} (h : Matches B Y X) (h' : Matches B Y Z) :
    Matches B Y (X-Z) := by
  obtain ⟨M,hm,he⟩ := h
  obtain ⟨N,hn,hf⟩ := h'
  exact ⟨_,hm.sub hn,by rw [cut_sub,cut_sub,he,hf]⟩

theorem Matches.left [Fintype U] (h : Matches B Y X) (A : Matrix V U K) :
    Matches B Y (A*X) := by
  obtain ⟨M,hm,he⟩ := h
  exact ⟨_,hm.left A,by rw [cut_mul,cut_mul,he]⟩

theorem Matches.rows (h : Matches B Y X) (f : V → U) :
    Matches B Y (X.submatrix f id) := by
  obtain ⟨M,hm,he⟩ := h
  exact ⟨_,hm.rows f,by rw [← cut_rows,← cut_rows,he]⟩

theorem contract [Fintype T] {A : Matrix U I K} {M : Matrix I J K} (f : T ↪ I)
    (h : ∀ i ∉ Set.range f, ∀ u j, A u i * M i j = 0) :
    A.submatrix id f * M.submatrix f id = A * M := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Fintype.sum_of_injective f f.injective _ _ (fun k hk => h k hk i j) (fun _ => rfl)

theorem Matches.supplement [DecidableEq I] (h : Matches B Y X) (hr : Reduced e Y)
    (hz : (cut B X).submatrix id e = 0) :
    Spans (Space.supplement B e Y) (cut B X) := by
  classical
  obtain ⟨M,hm,he⟩ := h
  rw [he] at hz ⊢
  let f : InsideRows B e ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨(M.submatrix id e).submatrix id f,?_⟩
  change (M.submatrix id e).submatrix id f * (cut B Y).submatrix f id = cut B M
  rw [contract f,← cut_mul,hr.expand hm]
  intro i hi l j
  have hu : B (e i) = false := by
    cases ht : B (e i)
    · rfl
    · exact (hi ⟨⟨i,ht⟩,rfl⟩).elim
  have hh := congrArg (fun A => A l i) hz
  simp [hu] at hh
  simp [hh]

theorem Matches.test [DecidableEq I] [Fintype T] {p : T → J}
    (h : Matches B Y X) (hr : Reduced e Y) (hp : Hits (Space.supplement B e Y) p) :
    cut B X = 0 ↔ (cut B X).submatrix id e = 0 ∧ (cut B X).submatrix id p = 0 := by
  constructor
  · intro hz; rw [hz]; exact ⟨rfl,rfl⟩
  · rintro ⟨he,hs⟩
    exact (hp.equal (h.supplement hr he)).mp hs

theorem inside_bound (B : J → Bool) (e : I → J) :
    Fintype.card (InsideRows B e) ≤ Fintype.card I :=
  Fintype.card_le_of_injective _ Subtype.val_injective

variable {m : ℕ}

def block (A : Support m) : Line m → Bool := A ∘ Prod.fst

omit [Fintype I] in
theorem cut_block (A : Support m) (X : Matrix U (Line m) K) :
    cut (block A) X = X * (1 - mask A K) := by
  rw [Matrix.mul_sub,Matrix.mul_one]
  ext i j
  cases he : A j.1 <;> simp [block,he]

theorem block_bound [DecidableEq I] {e : I → Line m} {Y : Matrix I (Line m) K}
    (hr : Reduced e Y) (A : Support m) :
    Fintype.card (InsideRows (block A) e) ≤ 2 * count A := by
  let f : InsideRows (block A) e → Fin 2 × {v // A v = true} :=
    fun i => ((e i).2,⟨(e i).1,i.property⟩)
  have hf : Function.Injective f := by
    intro i j he
    have h₁ : (e i).1 = (e j).1 := congrArg (fun z => z.2.val) he
    have h₂ : (e i).2 = (e j).2 := congrArg Prod.fst he
    exact Subtype.ext (hr.injective (Prod.ext h₁ h₂))
  simpa [count,Fintype.card_subtype] using Fintype.card_le_of_injective f hf

theorem total_bound [Fintype V] (sets : V → Support m) (e : I → Line m)
    (ha : ∀ i j, i ≠ j → Apart (sets i) (sets j)) :
    (∑ i, Fintype.card (InsideRows (block (sets i)) e)) ≤ Fintype.card I := by
  classical
  let f : ((i : V) × InsideRows (block (sets i)) e) → I := fun i => i.snd.val
  have hf : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    have hu : sets i (e u).1 = true := u.property
    have hv : sets j (e v).1 = true := v.property
    have h : u.val = v.val := he
    have hij : i = j := by
      by_contra hn
      rw [← h,ha i j hn _ hu] at hv
      contradiction
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext h)
  simpa only [Fintype.card_sigma] using Fintype.card_le_of_injective f hf

end Rank2.Forest.Space

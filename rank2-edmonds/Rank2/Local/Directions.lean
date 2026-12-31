import Rank2.Local.Closed

/-! Replacing the entire right matrix by any two-column realization of
the same proportionality relations. This preserves every restriction.
The replacement need not be a linear image of the original matrix. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

variable {U V W : Type} {L : Matrix (Line m) U K} {R : Matrix (Line m) V K}

def Share (L : Matrix I U K) (R : Matrix I V K) :=
  ∀ i j : I, ∀ c : K, (∀ u, L i u = c * L j u) ↔ (∀ v, R i v = c * R j v)

theorem Share.symm {L : Matrix I U K} {R : Matrix I V K} (h : Share L R) : Share R L :=
  fun i j c => (h i j c).symm

theorem Share.trans {L : Matrix I U K} {R : Matrix I V K} {O : Matrix I W K}
    (h : Share L R) (h' : Share R O) : Share L O :=
  fun i j c => (h i j c).trans (h' i j c)

theorem Share.zero_row {L : Matrix I U K} {R : Matrix I V K} (h : Share L R) (i : I) :
    (∀ u, L i u = 0) ↔ ∀ v, R i v = 0 := by simpa using h i i 0

theorem Share.cut (h : Share L R) (P : Area m) : Share (proj P K * L) (proj P K * R) := by
  intro i j c
  change (∀ u, (Forest.mask (bit P) K * L) i u = c * (Forest.mask (bit P) K * L) j u) ↔
    ∀ v, (Forest.mask (bit P) K * R) i v = c * (Forest.mask (bit P) K * R) j v
  cases hi : bit P i.1 <;> cases hj : bit P j.1 <;>
    simp only [Forest.mask_mul,hi,hj,ite_true,Bool.false_eq_true,ite_false,mul_zero]
  · simp
  · by_cases hc : c = 0
    · simp [hc]
    · simpa [eq_comm,hc] using h.zero_row j
  · exact h.zero_row i
  · exact h i j c

theorem ChangeRight (h : Share L R) (ha : Silent A B L) : Silent A B R := by
  refine silent_swap.mpr ((quiet_iff _).mpr ?_)
  intro v
  have he := (quiet_iff _).mp (silent_flip ha)
  apply quiet_closed
  intro t ht
  exact (h t.l t.r t.c).mp (fun u => ht _ (he u)) v

theorem Share.clip (h : Share L R) : Clip B L P a ↔ Clip B R P a :=
  ⟨ChangeRight (h.cut P),ChangeRight (h.symm.cut P)⟩

/-- A representative and an actual pivot value for every row. -/
structure Shape {I : Type} (L : Matrix I U K) (p : I → K) (f : I → I) : Prop where
  zero : ∀ i, p i = 0 ↔ ∀ u, L i u = 0
  rel : ∀ i j c, c ≠ 0 → ((∀ u, L i u = c * L j u) ↔ (f i = f j ∧ p i = c * p j))

def duo (p : I → K) (f : I → I) (z : I → K) : Matrix I (Fin 2) K :=
  of fun i j => if j = 0 then p i else p i * z (f i)

theorem Shape.duo {L : Matrix I U K} {p : I → K} {f : I → I} (h : Shape L p f)
    {z : I → K} (hz : Function.Injective z) : Share L (Local.duo p f z) := by
  intro i j c
  simp only [Fin.forall_fin_two,Local.duo,Matrix.of_apply,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false]
  by_cases hc : c = 0
  · simp [hc,← h.zero]; exact Or.inl
  rw [h.rel _ _ _ hc]
  constructor
  · rintro ⟨he,hc'⟩
    exact ⟨hc',by rw [hc',he,mul_assoc]⟩
  · rintro ⟨he,hc'⟩
    refine ⟨?_,he⟩
    by_cases hj : p j = 0
    · have hi := (h.zero i).mp (by rw [he,hj,mul_zero])
      exact ((h.rel i j c hc).mp (by simp [hi,(h.zero j).mp hj])).1
    rw [he,mul_assoc] at hc'
    exact hz (mul_left_cancel₀ hj (mul_left_cancel₀ hc hc'))

end Rank2.Local

import NR15.Root.Divide

/-! Axis weights for deterministic splitting. Arms are always
kept together by the input partition. Counting incident axes
directly lets each comparison run up to a weighted length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR53.Skew Matrix Finset NR15.Root.Path
variable {F I H : Type} [Field F] [Fintype I] [DecidableEq I] [DecidableEq F]
  {K : Matrix I I F} {w : I → ℕ} {a : ℕ} {i j : I} {S T : Finset I}
  {χ : I → Bool} {L : I → H}

def mass (w : I → ℕ) (S : Finset I) := ∑ i ∈ S, w i

def AllOrNone (L : I → H) (S : Finset I) :=
  ∀ i ∈ S, ∀ j, L j = L i → j ∈ S

def Proper (L : I → H) (K : Matrix I I F) (S : Finset I) :=
  S.Nonempty ∧ S ≠ univ ∧ AllOrNone L S ∧ RankOne K S Sᶜ

def hits (K : Matrix I I F) (i : I) := univ.filter (fun j => K j i ≠ 0)
def deg (K : Matrix I I F) (w : I → ℕ) (i : I) := mass w (hits K i)
def Exposed (K : Matrix I I F) (S : Finset I) (i : I) := ∃ j ∉ S, K j i ≠ 0

@[simp] theorem mem_hits : i ∈ hits K j ↔ K i j ≠ 0 := by simp [hits]

theorem mono (h : S ⊆ T) : mass w S ≤ mass w T := sum_le_sum_of_subset h

theorem part {α : Type} [AddCommMonoid α] (w : I → α) (S T : Finset I) :
    (∑ i ∈ T \ S, w i) + (∑ i ∈ T ∩ S, w i) = ∑ i ∈ T,w i := by
  have h : T \ (T ∩ S) = T \ S := by ext; simp
  simpa only [h] using sum_sdiff (f := w) (inter_subset_left : T ∩ S ⊆ T)

theorem outside (s : mass w S ≤ a) (t : 2*a < mass w T) :
    a < mass w (T \ S) := by
  have e := mono (w:=w) (inter_subset_right : T ∩ S ⊆ S)
  have b : mass w (T \ S) + mass w (T ∩ S) = mass w T := part w S _
  omega

theorem heavy (s : mass w S ≤ a) (h : a < deg K w i) : Exposed K S i := by
  by_contra! n
  apply not_lt.mpr _ h
  exact (mono (show hits K i ⊆ S from fun j t => Classical.byContradiction
    fun e => n ⟨j,e,mem_hits.mp t⟩)).trans s

theorem factor (rank : RankOne K S Sᶜ) (hi : i ∈ S) (hj : j ∈ S)
    (u : Exposed K S i) :
    ∃ b, (Exposed K S j → b ≠ 0) ∧ ∀ x ∉ S, K x j = b * K x i := by
  obtain ⟨c,d,e⟩ := rank
  obtain ⟨k,v,m⟩ := u
  have z (i) (b : i ∈ S) (x) (r : x ∉ S) := e _ b x (mem_compl.mpr r)
  have n := (mul_ne_zero_iff.mp ((z i hi k v) ▸ m)).2
  refine ⟨c j / c i,?_,?_⟩
  · rintro ⟨y,q,t⟩
    exact div_ne_zero (mul_ne_zero_iff.mp ((z j hj y q) ▸ t)).2 n
  intro x g
  rw [z _ hj x g,z _ hi x g]
  field_simp

theorem same_hits (rank : RankOne K S Sᶜ) (hi : i ∈ S) (hj : j ∈ S)
    (u : Exposed K S i) (v : Exposed K S j) :
    hits K i \ S = hits K j \ S := by
  obtain ⟨b,n,e⟩ := factor rank hi hj u
  ext x
  by_cases p : x ∈ S
  · simp [p]
  simp [p,e _ p,n v]

def Dense (K : Matrix I I F) (w : I → ℕ) (a : ℕ) (S : Finset I) :=
  mass w S ≤ a ∧ RankOne K S Sᶜ ∧ ∃ i ∈ S, 3*a < deg K w i

theorem Dense.exposed (h : Dense K w a S) (m : j ∈ S) (v : Exposed K S j) :
    2*a < deg K w j := by
  obtain ⟨s,r,i,t,b⟩ := h
  have e : mass w (hits K i \ S) + mass w (hits K i ∩ S) = deg K w i :=
    part w S _
  have l := (mono (w:=w) (inter_subset_right : hits K i ∩ S ⊆ S)).trans s
  rw [same_hits r t m (heavy s (by omega)) v] at e
  have c : mass w (hits K j \ S) ≤ deg K w j := mono sdiff_subset
  omega

theorem Dense.dichotomy (h : Dense K w a S) (m : j ∈ S) :
    2*a < deg K w j ∨ deg K w j ≤ a := by
  rcases lt_or_ge a (deg K w j) with t|t
  · exact Or.inl (h.exposed m (heavy h.1 t))
  exact Or.inr t

theorem Dense.shut (h : Dense K w a S) (m : j ∈ S) (c : deg K w j ≤ 2*a) :
    hits K j ⊆ S := fun _ v => Classical.byContradiction fun e =>
  not_lt.mpr c (h.exposed m ⟨_,e,mem_hits.mp v⟩)

theorem beyond (s : mass w S ≤ a) (t : a < mass w T) :
    ∃ j ∈ T, j ∉ S := by
  by_contra! h
  exact not_lt.mpr ((mono h).trans s) t

end NR15.Root.DNS

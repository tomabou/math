import Rank2.Large.Assign
import Rank2.Large.Near

/-! Integer labels, used as lower bounds for distances in the exchange
graph. No shortest path or matroid union theorem is assumed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint

open Finset Submodule
variable {E I K : Type} [Field K] [DecidableEq E] [Fintype E]
  [DecidableEq I] [Fintype I] {n d : ℕ}
  {A : Matrix I E K} {o : Owner n I E} {c : Fin n} {i : I}
  {X : Matrix (Slot n I) E K} {x y : E} {j k : Slot n I}
  {S : Finset E} {l : E → ℕ}

def price (o : Owner n I E) (l : E → ℕ) (d : ℕ) (j : Slot n I) : ℕ :=
  match o j with
  | none => d
  | some y => l y

structure Roots (A : Matrix I E K) (S : Finset E) (o : Owner n I E)
    (X : Matrix (Slot n I) E K) (l : E → ℕ) (d : ℕ) : Prop where
  coords : Coordinates A o X
  valid : Valid S o
  free : ∀ x ∈ S, ¬Held o x → l x = 0
  admissible : ∀ j x, X j x ≠ 0 → price o l d j ≤ l x + 1

omit [Fintype E] [DecidableEq E] in
theorem initial (A : Matrix I E K) (S : Finset E) (n : ℕ) :
    Roots A S (fun _ => none) (start A n) (fun _ => 0) 1 :=
  ⟨start_spec A n,blank S n I,fun _ _ _ => rfl,fun _ _ _ => le_rfl⟩

def layer (S : Finset E) (l : E → ℕ) (i : ℕ) := S.filter (fun x => l x ≤ i)

def band (S : Finset E) (l : E → ℕ) (i : ℕ) :=
  (layer S l (i+1) \ layer S l i).card

omit [Fintype E] in
theorem band_add (S : Finset E) (l : E → ℕ) (i : ℕ) :
    band S l i + (layer S l i).card = (layer S l (i+1)).card :=
  card_sdiff_add_card_eq_card (by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,Nat.le.step (mem_filter.mp hx).2⟩)

omit [Fintype E] in
theorem some_band {t : ℕ} (ht : 0 < t) (S : Finset E) (l : E → ℕ) :
    ∃ i < t, t * band S l i ≤ S.card := by
  have he : (∑ i ∈ range t, band S l i) + (layer S l 0).card = (layer S l t).card := by
    clear ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,add_right_comm,ih,Nat.add_comm,band_add]
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range t) (band S l) (nonempty_range_iff.mpr ht.ne')
  have hl : ∑ _ ∈ range t, band S l i ≤ ∑ k ∈ range t, band S l k := sum_le_sum hmin
  simp only [sum_const,card_range,smul_eq_mul] at hl
  have hu : (layer S l t).card ≤ S.card := card_le_card (filter_subset _ _)
  exact ⟨i,mem_range.mp hi,by omega⟩

theorem Roots.layer_cover (h : Roots A S o X l d) (i : ℕ) :
    (S \ layer S l i).card + total (fun c => sets o c ∩ layer S l i) = total (sets o) := by
  apply (h.coords.pack h.valid).cover
  intro x hx
  rw [mem_used_sets]
  by_contra hf
  obtain ⟨hs,hl⟩ := mem_sdiff.mp hx
  exact hl (mem_filter.mpr ⟨hs,(h.free x hs hf).le.trans (Nat.zero_le _)⟩)

theorem Roots.span_step (h : Roots A S o X l d) {i : ℕ} (hi : i+1 < d) (c : Fin n) :
    space A (layer S l i) ≤ space A (sets o c ∩ layer S l (i+1)) := by
  apply span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  have hx' := (mem_filter.mp hx).2
  apply h.coords.col_span
  intro k hn
  have hp := h.admissible (c,k) x hn
  cases he : o (c,k) with
  | none =>
    simp [price,he] at hp
    omega
  | some y =>
    simp [price,he] at hp
    exact ⟨y,mem_inter.mpr ⟨mem_sets.mpr ⟨k,he⟩,mem_filter.mpr ⟨h.valid.sub he,
      hp.trans (Nat.succ_le_succ hx')⟩⟩,rfl⟩

theorem Roots.near (h : Roots A S o X l d) {i η : ℕ} (hi : i+1 < d)
    (hb : band S l i ≤ η) :
    Near (cols A) S η (sets o) (layer S l i) := by
  have hk := h.coords.pack h.valid
  refine ⟨hk,filter_subset _ _,?_⟩
  have hl : n * (cols A).r (layer S l i) ≤ total (fun c => sets o c ∩ layer S l (i+1)) := by
    calc
      _ = ∑ _ : Fin n, (cols A).r (layer S l i) := by simp
      _ ≤ _ := sum_le_sum fun c _ =>
        (Submodule.finrank_mono (h.span_step hi c)).trans ((cols A).size _)
  have ha := h.layer_cover (i+1)
  have hs := band_add S l i
  have h₁ := card_sdiff_add_card_eq_card (show layer S l i ⊆ S from filter_subset _ _)
  have h₂ := card_sdiff_add_card_eq_card (show layer S l (i+1) ⊆ S from filter_subset _ _)
  unfold cut
  omega

theorem Roots.remaining (h : Roots A S o X l d) {t : ℕ} (ht : 0 < t) (hd : t < d) :
    t * cap (cols A) S n ≤ t * total (sets o) + S.card := by
  obtain ⟨i,hi,hb⟩ := some_band ht S l
  have hu := Nat.mul_le_mul_left t (h.near (i := i) (by omega) le_rfl).primal
  rw [Nat.mul_add] at hu
  exact hu.trans (Nat.add_le_add_left hb _)

end Rank2.Large.Paint

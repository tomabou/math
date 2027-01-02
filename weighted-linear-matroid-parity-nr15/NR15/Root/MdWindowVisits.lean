import NR15.Root.MdWindowGap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split.Pages.LocalPath
open Finset Phys Phys.Bands Phys.Reader Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Wedge.Spin.Fold

open Branched Branched.Reduce
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H D k p q a b : ℕ}
  {γ : Fin n → Bool} {lit : Mem Bool} {i : Fin n}
  {t : Replace.Packet F} {vs : List (Slip F (Fin n))} {x : Job F}

variable {j : Fin x.width} {U : List (Fin x.width)}
  {w : Plan} {d : Table} {l : ℕ}


variable {lo hi : ℕ}
local notation "at₀" => Peel.zone (Job.width x) (Prod.fst x)
local notation "shade₀" => colors (Job.width x) lit
def nearEnds (lit : Mem Bool) (x : Job F) (j : Fin x.width) (lo hi : ℕ) :=
  (shortEnds lit x j hi).filter fun p => lo ≤ (encodeEnd lit x p).1

theorem near_count (v : Bands.Compact x.width lit x.1) (j : Fin x.width) (lo hi : ℕ) :
    (nearEnds lit x j lo hi).card ≤ (hi-lo+1)*2 := by
  let T := (Icc lo hi) ×ˢ (univ : Finset Bool)
  have h : (nearEnds lit x j lo hi).card ≤ T.card := by
    apply card_le_card_of_injOn (encodeEnd lit x)
    · intro i a
      obtain ⟨u,z⟩ := mem_filter.mp a
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨z,(mem_filter.mp u).2.2⟩,mem_univ _⟩
    intro i a k b e
    rcases lt_trichotomy i k with l|l|l
    · exact (separated v (mem_filter.mp a).1 (mem_filter.mp b).1 l e).elim
    · exact l
    exact (separated v (mem_filter.mp b).1 (mem_filter.mp a).1 l e.symm).elim
  simp [T] at h
  omega

theorem near_cover (v : OpenInput lit x U)
    (l₀ : touches lit x j a) (r : touches lit x j q) (u₀ : a ≤ q)
    (f₀ : lo ≤ (keyAt lit x a).1.card) (s : (keyAt lit x q).1.card ≤ hi) :
    ∃ B : Finset ℕ, B.card ≤ 4*(hi-lo)+7 ∧
      ∀ k, a ≤ k → k ≤ q → touches lit x j k →
        lo ≤ (keyAt lit x k).1.card → (keyAt lit x k).1.card ≤ hi → k+1 ∈ B := by
  obtain ⟨T,u,m⟩ := window_indices v u₀ r.1 l₀.2.1 r.2.1 f₀ s
  have y := once_plan v
  obtain ⟨f,g⟩ := y.assign
  refine ⟨insert (q+1) (((nearEnds lit x j lo hi).image (stop (build lit x))) ∪ T.image f),?_,?_⟩
  · apply (card_insert_le ..).trans
    apply (Nat.succ_le_succ (card_union_le ..)).trans
    have p := card_image_le (s:=nearEnds lit x j lo hi) (f:=stop (build lit x))
    have a := card_image_le (s:=T) (f:=f)
    have t := near_count v.compact j lo hi
    omega
  rintro k n₀ e ⟨u₁,h,l,b,rfl⟩ d₁ d₀
  rw [mem_insert]
  rcases e.eq_or_lt with z|z
  · exact Or.inl (congrArg Nat.succ z)
  right
  obtain ⟨p,a₁,b₁,c⟩ := final_event (outline v.compact).proper y b
  change p < (stops lit x).1 at a₁
  rcases c with c|⟨i,o,t,c⟩
  · apply mem_union_left
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr a₁,?_⟩,?_⟩,c.symm⟩
    · rw [stop_eq a₁] at c
      rw [← Nat.succ.inj c]
      exact ⟨h,d₀⟩
    rw [stop_eq a₁] at c
    rw [encodeEnd,← Nat.succ.inj c]
    exact d₁
  apply mem_union_right
  refine mem_image.mpr ⟨i,?_,(g i o p t).trans c.symm⟩
  let j₀ : Fin x.width := ⟨i,mem_range.mp (mem_filter.mp o).1⟩
  refine m j₀ (mem_filter.mp o).2
    (incoming v.compact a₁ b₁ (c.trans_lt t.2.2) h z r.1 r.2.1 j₀ c) ?_
  intro e
  have e₀ : j₀ ∈ at₀ (finalPos (build lit x) l) := nested_zones v n₀ u₁ l₀.2.1 h e
  have b₂ := c.trans_lt t.2.2
  rw [stop_eq a₁] at b₂
  rw [start_eq a₁.le] at b₁
  have d := (membership v.compact a₁ b₁ (by omega) j₀).mp e₀
  exact (Nat.not_succ_le_self _) (c.trans_le d)

theorem near_visits (v : OpenInput lit x U) (lo hi : ℕ) (j : Fin x.width) :
    ((reached lit x j).filter fun k =>
      lo ≤ (keyAt lit x k).1.card ∧ (keyAt lit x k).1.card ≤ hi).card ≤ 4*(hi-lo)+7 := by
  let S := (reached lit x j).filter fun k =>
    lo ≤ (keyAt lit x k).1.card ∧ (keyAt lit x k).1.card ≤ hi
  change S.card ≤ _
  by_cases a : S.Nonempty
  · have h := mem_filter.mp (S.max'_mem a)
    have l := mem_filter.mp (S.min'_mem a)
    obtain ⟨B,u,g⟩ := near_cover v (mem_filter.mp l.1).2 (mem_filter.mp h.1).2
      (S.min'_le _ (S.max'_mem a)) l.2.1 h.2.2
    refine le_trans ?_ u
    apply card_le_card_of_injOn Nat.succ
    · intro i e
      have t := mem_filter.mp e
      exact g i (S.min'_le _ e) (S.le_max' _ e) (mem_filter.mp t.1).2 t.2.1 t.2.2
    exact fun _ _ _ _ e => Nat.succ.inj e
  simp [not_nonempty_iff_eq_empty.mp a]

end NR53.Postorder.Split.Pages.LocalPath

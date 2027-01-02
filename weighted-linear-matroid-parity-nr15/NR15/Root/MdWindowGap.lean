import NR53.RobinSplitDepth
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
def occupied (x : Job F) (k : ℕ) :=
  (univ : Finset (Fin x.width)).filter fun i =>
    i ∈ Peel.zone x.width x.1 k ∧ x.changed i.val = true

def dark (lit : Mem Bool) (x : Job F) (k : ℕ) :=
  (occupied x k).filter fun i => (colors x.width lit) i = true

theorem occupied_in : j ∈ occupied x k ↔ j ∈ at₀ k ∧ x.changed j.val = true :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem dark_in : j ∈ dark lit x k ↔ j ∈ (keyAt lit x k).1 ∧ x.changed j.val = true := by
  rw [dark,mem_filter,occupied_in]
  change ((_ ∧ _) ∧ _) ↔ j ∈ rows (shade₀) (at₀ k) ∧ _
  rw [in_rows]
  tauto

theorem balanced_window (v : OpenInput lit x U) (m : k < x.count) :
    #(occupied x k) ≤ 2 * #(dark lit x k) + 2 ∧
      2 * #(dark lit x k) ≤ #(occupied x k) + 2 := by
  obtain ⟨π,K,y,_,_⟩ := v.licensed
  obtain ⟨j,a,q⟩ := y.point m
  obtain ⟨Z,h,b,e⟩ := q.side
  have l : -1 ≤ sides lit x j ∧ sides lit x j ≤ 1 := by
    unfold sides Branched.signs;split <;> decide
  have u : -1 ≤ onSide {i | i ∈ U} (sides lit x) a ∧ onSide {i | i ∈ U} (sides lit x) a ≤ 1 := by
    unfold onSide sides Branched.signs
    split_ifs <;> decide
  have z : Z.toFinset = occupied x k := by
    ext i
    rw [List.mem_toFinset,b i,occupied_in]
    exact and_congr (q.area i).symm (y.readable.flip i).symm
  have r : (Z.filter (shade₀)).toFinset = dark lit x k := by
    ext i
    rw [dark,mem_filter,← z,List.mem_toFinset,List.mem_toFinset,List.mem_filter]
  have f := sign_count (shade₀) Z
  change weight (sides lit x) Z = _ at f
  rw [← z,← r,List.toFinset_card_of_nodup h,List.toFinset_card_of_nodup (h.filter _)]
  omega

theorem nested_zones (v : OpenInput lit x U)
    (u : p ≤ q) (m : q < x.count) (l : j ∈ at₀ p) (r : j ∈ at₀ q) :
    at₀ p ⊆ at₀ q := by
  rcases u.eq_or_lt with rfl|a
  · exact Set.Subset.refl _
  exact fun _ h => v.compact.nested m a l r h

theorem window_indices (v : OpenInput lit x U)
    (u : p ≤ q) (m : q < x.count) (l : j ∈ at₀ p) (r : j ∈ at₀ q)
    (a : lo ≤ (keyAt lit x p).1.card) (b : (keyAt lit x q).1.card ≤ hi) :
    ∃ T : Finset ℕ, T.card ≤ 2*(hi-lo)+4 ∧ ∀ i : Fin x.width,
      x.changed i.val = true → i ∈ at₀ q → i ∉ at₀ p → i.val ∈ T := by
  have c := nested_zones v u m l r
  have v₀ : occupied x p ⊆ occupied x q := by
    intro i h
    obtain ⟨s,d⟩ := occupied_in.mp h
    exact occupied_in.mpr ⟨c s,d⟩
  have v₁ : (keyAt lit x p).1 ⊆ (keyAt lit x q).1 := by
    intro i h
    exact in_rows.mpr ⟨c (in_rows.mp h).1,(in_rows.mp h).2⟩
  have v₂ : dark lit x p ⊆ dark lit x q := by
    intro i h
    obtain ⟨s,d⟩ := dark_in.mp h
    exact dark_in.mpr ⟨v₁ s,d⟩
  have v₃ : dark lit x q \ dark lit x p ⊆ (keyAt lit x q).1 \ (keyAt lit x p).1 := by
    intro i h
    rw [mem_sdiff,dark_in,dark_in] at h
    exact mem_sdiff.mpr ⟨h.1.1,fun z => h.2 ⟨z,h.1.2⟩⟩
  have v₄ := card_le_card v₃
  rw [card_sdiff_of_subset v₁,card_sdiff_of_subset v₂] at v₄
  refine ⟨(occupied x q \ occupied x p).image Fin.val,card_image_le.trans ?_,?_⟩
  · rw [card_sdiff_of_subset v₀]
    have e₀ := balanced_window v m
    have e₁ := balanced_window v (u.trans_lt m)
    omega
  intro i y z w
  exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨occupied_in.mpr ⟨z,y⟩,fun t => w (occupied_in.mp t).1⟩,rfl⟩

end NR53.Postorder.Split.Pages.LocalPath

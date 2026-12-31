import Rank2.Forest.ExteriorSpace
import Rank2.Forest.Mark

/-! Accounting for the row space of Q-Q₀. Matched old and new trees
cancel exactly. An unmatched candidate contributes just its predicted
row. Each activation supplies the two new coordinate rows. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Matrix Space Charge

variable {I J H U V K : Type} [Field K] [Fintype I] {m : ℕ}
    {Y : Matrix I (Line m) K}

theorem Space.Spans.sum {s : Finset H} {D : H → Matrix U (Line m) K}
    (h : ∀ i ∈ s, Spans Y (D i)) : Spans Y (∑ i ∈ s, D i) :=
  Finset.sum_induction D (Spans Y) (fun _ _ => Spans.add) (.zero _) h

theorem mask_delta {D E : Support m} (h : Inside D E)
    (hs : ∀ i, D i = false → E i = true → ∀ j, Spans Y (covSpike (i,j) 1)) :
    Spans Y (mask E K - mask D K) := by
  apply Spans.all_rows
  rintro ⟨i,j⟩
  cases hd : D i
  · cases he : E i
    · have hz : atRow (mask E K - mask D K) (i,j) = 0 := by
        ext x q
        simp [mask,Matrix.diagonal_apply,he,hd]
      rw [hz]
      exact .zero _
    · have hz : atRow (mask E K - mask D K) (i,j) = covSpike (i,j) 1 := by
        ext x q
        simp [mask,Matrix.diagonal_apply,he,hd,covSpike,eq_comm (a := (i,j)) (b := q)]
      rw [hz]
      exact hs i hd he j
  · have hz : atRow (mask E K - mask D K) (i,j) = 0 := by
      ext x q
      simp [mask,Matrix.diagonal_apply,h i hd,hd]
    rw [hz]
    exact .zero _
theorem matched_sum [Fintype H] [Fintype J] {A : H → Mid m K} {B : J → Mid m K}
    {P : H → J → Prop}
    (left : ∀ a b c, P a c → P b c → a = b)
    (right : ∀ a b c, P a b → P a c → b = c)
    (eq : ∀ a b, P a b → A a = B b)
    (add : ∀ a, (¬∃ b, P a b) → Spans Y (A a))
    (sub : ∀ b, (¬∃ a, P a b) → Spans Y (B b)) :
    Spans Y ((∑ a, A a) - (∑ b, B b)) := by
  classical
  let S := Finset.univ.filter fun a => ∃ b, P a b
  let T := Finset.univ.filter fun b => ∃ a, P a b
  have hf (a : H) (ha : a ∈ S) : ∃ b, P a b := (Finset.mem_filter.mp ha).2
  have he : ∑ a ∈ S, A a = ∑ b ∈ T, B b := by
    apply Finset.sum_bij (fun a ha => (hf a ha).choose)
    · exact fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,(hf a ha).choose_spec⟩
    · intro a ha b hb hab
      have hu := (hf a ha).choose_spec
      rw [hab] at hu
      exact left _ _ _ hu (hf b hb).choose_spec
    · intro b hb
      obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hb).2
      have hm : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,ha⟩
      exact ⟨a,hm,right _ _ _ (hf a hm).choose_spec ha⟩
    · exact fun a ha => eq _ _ (hf a ha).choose_spec
  unfold S T at he
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => ∃ b, P a b) A,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => ∃ a, P a b) B,
    he,add_sub_add_left_eq_sub]
  exact (Spans.sum (fun a ha => add a (Finset.mem_filter.mp ha).2)).sub
    (Spans.sum (fun b hb => sub b (Finset.mem_filter.mp hb).2))

namespace Atlas

variable {F : Atlas m H} {G : Atlas m J} {C D : Mid m K} {b d : Right m K}
    {R : Matrix (Line m) U K} {S : Matrix (Line m) V K}

def Same (F : Atlas m H) (G : Atlas m J) (C D : Mid m K) (b d : Right m K)
    (i : F.Chosen) (j : G.Chosen) :=
  F.set i = G.set j ∧ (F.pieces C b i).output = (G.pieces D d j).output

omit [Fintype I] in
theorem Valid.set_injective (h : F.Valid C b R) : Function.Injective F.set := by
  intro i j he
  apply (covers_of_valid h).unique _ (F.tree j).mem
  rw [he]
  exact (F.tree j).mem

variable [Fintype H] [Fintype J]

theorem Valid.q_eq (h : F.Valid C b R) :
    F.Q C b = mask F.active K - ∑ i : F.Chosen, (F.pieces C b i).output := by
  have e : 1 - mask (fun i => !F.active i) K = mask F.active K := by
    ext i j
    cases hi : F.active i.1 <;> simp [mask,Matrix.diagonal_apply,hi,Matrix.one_apply]
  rw [Q,projection,h.passive_mask,← sub_sub,e]
theorem Valid.projected_delta (h : F.Valid C b R) (h' : G.Valid D d S)
    (he : Inside F.active G.active)
    (hs : ∀ i, F.active i = false → G.active i = true → ∀ j, Spans Y (covSpike (i,j) 1))
    (hold : ∀ i : F.Chosen, (¬∃ j, Same F G C D b d i j) →
      Spans Y ((F.tree i).predicted C b))
    (hnew : ∀ j : G.Chosen, (¬∃ i, Same F G C D b d i j) →
      Spans Y ((G.tree j).predicted D d)) :
    Spans Y (G.Q D d - F.Q C b) := by
  have hm : Spans Y ((∑ i : F.Chosen, (F.pieces C b i).output) -
      (∑ j : G.Chosen, (G.pieces D d j).output)) := by
    refine matched_sum (P := Same F G C D b d) ?_ ?_ (fun _ _ h => h.2) ?_ ?_
    · exact fun _ _ _ e f => Subtype.ext (h.set_injective (e.1.trans f.1.symm))
    · exact fun _ _ _ e f => Subtype.ext (h'.set_injective (e.1.symm.trans f.1))
    · exact fun i hi => (hold i hi).left (F.pieces C b i).e
    · exact fun j hj => (hnew j hj).left (G.pieces D d j).e
  rw [h.q_eq,h'.q_eq]
  convert (mask_delta he hs).add hm using 1
  abel

end Atlas
end Rank2.Forest

import FastLDMI.Tier.Contact.First

/-! # The small-branch journal retains precisely the earliest measurements -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Contact
open Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}


theorem absent (o : Adapt.Output K k m) (A : Sq K m) (h : n ≤ k)
    (d : ∀ α : Fin k, α.val < n → tiny t F α → ¬both e F α i j) :
    (chronology t e F o A n h).2 i j = none := by
  unfold chronology
  induction n with
  | zero => rfl
  | succ n ih =>
    let α : Fin k := ⟨n,h⟩
    rw [Pass.up_step _ α]
    have v := ih α.isLt.le fun β b => d β (Nat.lt_succ_of_lt b)
    by_cases q : tiny t F α
    · rw [keep_true q]
      exact (omit_pair _ _ (d α (Nat.lt_succ_self _) q)).trans v
    rw [keep_false q]; exact v

theorem stable {a : K} (v : p ≤ k) (w : n ≤ p)
    (b : (chronology t e F o P n (w.trans v)).2 i j = some a) :
    (chronology t e F o P p v).2 i j = some a := by
  unfold chronology at *
  induction p,w using Nat.le_induction with
  | base => exact b
  | succ p w ih =>
    let α : Fin k := ⟨p,v⟩
    rw [Pass.up_step _ α]
    have d := ih α.isLt.le b
    by_cases q : tiny t F α
    · rw [keep_true q]; exact retained e F α _ d
    rw [keep_false q]; exact d

theorem early (v : Regular t F) (g : Sound z e D o) (a : Alt P)
    (h : Meets e F i j α.val) (w : both e F α i j) (q : tiny t F α) :
    (chronology t e F o P k le_rfl).2 i j =
      some ((canonical o P (Reform.zones e F)).contacts i j) := by
  rw [get g a h]
  apply stable le_rfl α.isLt
  have b : (chronology t e F o P α.val α.isLt.le).2 i j = none :=
    absent o P _ (fun _ f _ => premature h f)
  have u : (chronology t e F o P α.val α.isLt.le).1 =
      Pass.up (post o) α.val h.1 P := (fst_chronology ..).trans (up_to v q o P le_rfl)
  unfold chronology at *
  rw [Pass.up_step _ α,keep_true q]
  simp only [note,store _ _ w,save,b,u]

theorem late (d : Regular t F) (o : Adapt.Output K k m) (A : Sq K m)
    (h : Meets e F i j n)
    (q : ∀ α : Fin k, α.val = n → high t F α) :
    (chronology t e F o A k le_rfl).2 i j = none ∧
      ∀ β : Fin k, tiny t F β → β.val < n := by
  have v : ∀ β : Fin k, tiny t F β → β.val < n := by
    intro β tβ
    by_contra! ht
    rcases ht.eq_or_lt with y|y
    · exact tβ (q β y.symm)
    let α : Fin k := ⟨n,y.trans β.isLt⟩
    exact d.lower (show α < β from y) tβ (q α rfl)
  exact ⟨absent o A le_rfl (fun β _ w => premature h (v β w)),v⟩

end
end FastLDMI.Tier.Contact

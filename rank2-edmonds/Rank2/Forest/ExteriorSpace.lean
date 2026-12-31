import Rank2.Forest.TableSpace
import Rank2.Forest.Terminal

/-! Completeness of the third table check in the maintained space. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Internal Matrix Charge

variable {m : ℕ} {I H J K : Type} [Field K] [Fintype I]
    {B : Support m} {a b : Right m K} {C Q M N : Mid m K}
    {Y : Matrix I (Line m) K} {p q u : Line m}

omit [Fintype I] in
theorem old_proportional (h : Coherent B b a) (hp : a p () ≠ 0)
    (hz : ∀ i j : Line m, B i.1 = true → B j.1 = false → residual a p M i j = 0)
    (hq : B q.1 = true) {i j : Line m} (hi : B i.1 = true) (hj : B j.1 = false) :
    residual b q M i j = 0 := by
  obtain ⟨x,hx⟩ := h
  have he (r : Line m) (hr : B r.1 = true) : a r () = x * b r () :=
    congrArg (fun z : Vec K => z r.2 ()) (hx r.1 hr)
  have h₁ := hz i j hi hj
  have h₂ := hz q j hq hj
  rw [residual_apply,he i hi] at h₁
  rw [residual_apply,he q hq] at h₂
  apply mul_left_cancel₀ hp
  rw [residual_apply,mul_zero]
  linear_combination b q () * h₁ - b i () * h₂

theorem take_residual (hp : B p.1 = true) (b : Right m K) (M : Mid m K) :
    take B (residual b p M) =
      residual (take B b) ⟨p,hp⟩ (take B M) := by
  ext i j
  simp [take]

theorem residual_matches (hp : B p.1 = true)
    (hm : Matches (block B) Y (take B M) ∨
      ∀ i j : Line m, B i.1 = true → B j.1 = false → residual b p M i j = 0)
    (hs : Spans Y (N-M)) :
    Matches (block B) Y (take B (residual b p N)) := by
  have hr : Matches (block B) Y (take B (residual b p M)) := by
    rcases hm with h|h
    · rw [take_residual hp]
      exact h.residual
    · exact .zero (fun i j hj => h i _ i.property hj)
  have hd := (hs.residual b p).take B
  rw [residual_sub] at hd
  change Spans Y (take B (residual b p N) - take B (residual b p M)) at hd
  simpa only [sub_add_cancel] using (Matches.of_spans _ hd).add hr

variable [Fintype H] {F : Atlas m H}
    {R : Matrix (Line m) J K} {s : H → Finset H} {ref : H → Line m}
/-- Rows to retain when B no longer has a usable interval record. -/
structure Stocked (F : Atlas m H) (B : Support m) (M : Mid m K)
    (ref : H → Line m) (Y : Matrix I (Line m) K) : Prop where
  fresh : ∀ i : Line m, B i.1 = true → F.active i.1 = false → Spans Y (atRow M i)
  doubled : ∀ i, Inside (F.set i) B → 2*count (F.set i) ≤ count B →
    Spans Y (take (F.set i) M)
  representative : ∀ i, Inside (F.set i) B → count B < 2*count (F.set i) →
    Spans Y (atRow M (ref i))

theorem stocked_matches (hv : F.Valid C a R)
    (ht : ∀ i u, B u = true → F.set i u = true → Inside (F.set i) B)
    (hl : ∀ i, Inside (F.set i) B → F.Partners C a (ref i) i (s i))
    (hp : ∀ i, Inside (F.set i) B → a (ref i) () ≠ 0)
    (hn : ∀ i, Inside (F.set i) B → ∀ j ∈ s i, Inside (F.set j) B)
    (hs : Stocked F B (C*F.Q C a) ref Y) :
    Matches (block B) Y (take B (C*F.Q C a)) := by
  apply Matches.all_rows
  intro r
  change Matches (block B) Y (atRow (C*F.Q C a) r.val)
  cases he : F.active r.val.1
  · exact .of_spans _ (hs.fresh _ r.property he)
  obtain ⟨i,hi⟩ := hv.cover _ he
  have hm := ht _ _ r.property hi
  rcases le_or_gt (2*count (F.set i)) (count B) with h|h
  · exact .of_spans _ ((hs.doubled i hm h).atRow ⟨r.val,hi⟩)
  · exact ratio_matches (hp i hm) (hs.representative i hm h)
      (fun _ hj => (hl i hm).unsaturated hv hm (hn i hm) h hi hj)

theorem stable_matches (hv : F.Valid C a R) {i : H} {s : Finset H}
    (hl : F.Partners C a p i s) (hp : a p () ≠ 0)
    (hn : ∀ j ∈ s, Inside (F.set j) (F.set i))
    (hc : Coherent (F.set i) b a) (hq : F.set i q.1 = true)
    (hs : Spans Y (N-C*F.Q C a)) :
    Matches (block (F.set i)) Y (take (F.set i) (residual b q N)) := by
  have hu := Atlas.tree_pos F i
  refine residual_matches hq (Or.inr ?_) hs
  intro r j hr hj
  exact old_proportional hc hp (fun _ _ h₁ h₂ =>
    hl.unsaturated hv (fun _ h => h) hn (by omega) h₁ h₂) hq hr hj

end Rank2.Forest.Space

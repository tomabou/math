import NR15.WP.Cursor

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

structure Latest (H : Finset ℕ) (a : Col F) (s : ℕ → ℕ) (i y : ℕ) : Prop where
  found : 0 < y → y-1 ∈ H ∧ a (y-1) ≠ 0 ∧ s (y-1) ≠ s i
  upper : ∀ k ∈ H, y ≤ k → a k ≠ 0 → s k = s i

def EndAt (H : Finset ℕ) (a : Col F) (y : ℕ) :=
  (0 < y → y-1 ∈ H ∧ a (y-1) ≠ 0) ∧ ∀ k ∈ H, y ≤ k → a k = 0

theorem EndAt.latest (e : EndAt H a u) (g : Short R a i) (v : H ⊆ R)
    (f : Earlier s i) : Latest H a s i u := by
  refine ⟨fun h => ?_,fun k w l t => False.elim (t (e.2 k w l))⟩
  have t := e.1 h
  exact ⟨t.1,t.2,fun w => t.2 (g _ (v t.1) (f _ w))⟩

theorem EndAt.small (e : EndAt (pane R mn mx) a u)
    (h : Short R a mx) : Short R a (max mn u) := by
  intro j hj lt
  rcases lt_or_ge j mx with l|l
  · exact e.2 _ (mem_pane.mpr ⟨hj,(max_le_iff.mp lt).1,l⟩) (max_le_iff.mp lt).2
  exact h _ hj l

theorem Data.endAt (g : Data v₀ (crop mn mx a)) (l : On R a) :
    EndAt (pane R mn mx) a (hi v₀) := by
  constructor
  · intro h
    have z := (g.high.resolve_left fun e => h.ne' e.1).2
    have y := crop_present l z
    obtain ⟨_,x,w⟩ := mem_pane.mp y
    rw [crop_at x w] at z
    exact ⟨y,z⟩
  intro k hk t
  obtain ⟨_,x,y⟩ := mem_pane.mp hk
  rw [← crop_at (a:=a) x y]
  exact by_contra fun h => (Nat.not_succ_le_self k) ((g.large _ h).trans t)

namespace Cursor
variable {z₀ : Cursor F X}
theorem lt (v : Sensor F X) (z : Cursor F X) : find v z ≤ z.1.2 := seek_le .. 

theorem test_spec (w : TraceOf H a z₀.1.1) (u : ShowAt H (value sens z₀) a)
    (l : label z₀ = s) (e : z₀.2.1.2.2 = i) (j : ℕ) (h : j < z₀.1.1.1) :
    test sens (z₀,j) = true ↔ s (addr z₀ j) ≠ s i ∧ a (addr z₀ j) ≠ 0 := by
  simp only [test,l,e,Bool.and_eq_true,decide_eq_true_eq,u _ (w.1 _ h),addr]

theorem spec (w : TraceOf H a z₀.1.1) (u : ShowAt H (value sens z₀) a)
    (l : label z₀ = s) (e : z₀.2.1.2.2 = i) (k : z₀.1.2 ≤ z₀.1.1.1)
    (v : Beyond z₀.1.1 z₀.1.2 a s i) :
    Latest H a s i (main sens z₀).2 ∧ Beyond z₀.1.1 (find sens z₀) a s i := by
  have y := seek_spec (test sens) z₀ z₀.1.2
  have d := (lt sens z₀).trans k
  have m : Beyond z₀.1.1 (find sens z₀) a s i := by
    intro j hj le n
    rcases lt_or_ge j z₀.1.2 with r|r
    · exact by_contra fun z => le.not_gt (y.2 _ r
        ((test_spec w u l e j hj).mpr ⟨z,n⟩))
    exact v _ hj r n
  refine ⟨⟨?_,?_⟩,m⟩
  · simp only [main]
    split
    · omega
    next ne =>
      intro _
      have pos := Nat.pos_of_ne_zero ne
      have small : find sens z₀ - 1 < z₀.1.1.1 := by omega
      have c := (test_spec w u l e _ small).mp (y.1 pos)
      exact ⟨w.1 _ small,c.2,c.1⟩
  intro j hj b q
  obtain ⟨a₀,z,rfl⟩ := w.2.2 j hj q
  apply m a₀ z _ q
  by_contra! r
  simp only [main,addr,ite_eq_right (show find sens z₀ ≠ 0 by omega)] at b
  have x : z₀.1.1.2 a₀ ≤ z₀.1.1.2 (find sens z₀ - 1) := by
    rcases (show a₀ ≤ find sens z₀ - 1 by omega).eq_or_lt with eq|q
    · rw [eq]
    exact (w.2.1 _ _ q (by omega)).le
  omega
end Cursor

end NR15.WP

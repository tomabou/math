import NR15.WP.Replay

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

namespace Back
open Front (Book Fit Chief Query Step Sync)
variable {g : Book R V A sens} {s₀ s₁ s₂ : Front.State F X}
  {r₂ : Reply F} {test₀ : Measure.Answer F} {z₀ z₁ z₂ : Z × Hub F}
  {m₀ m₁ : Msg F} {base₀ : ℕ}

theorem restricted (u : On R a) (w : Short R a k) : cap k a = a := by
  funext i
  rw [cap];split
  · rfl
  next r => exact (by_contra fun z => z (w i (u i (Ne.symm z)) (not_lt.mp r)).symm)

theorem truncate (a : Col F) (k l : ℕ) :
    cap k (cap l a) = cap (min l k) a := by
  ext; simp [cap,lt_min_iff];split_ifs <;> grind

/-- The array can retain a suffix in higher blocks. Its minimum
nonzero index, when below the bound, is still exact. -/
structure Shown (v : Vector F) (u : ℕ) (a : Col F) : Prop where
  data : Data v (vec v)
  eq : cap u (vec v) = a

theorem show_data (h : Data v₀ a) (t : On R a) (s : Short R a u) : Shown v₀ u a := by
  refine ⟨h.cells.symm ▸ h,?_⟩
  rw [h.cells,restricted t s]

theorem Shown.trim (h : Shown v₀ u a) (k : ℕ) : Shown v₀ (min u k) (cap k a) :=
  ⟨h.data,by rw [← h.eq,truncate]⟩

theorem Shown.fits (h : Shown v₀ u a) (s : Short R a k) (t : On R a) (l : k ≤ u) :
    Shown v₀ k a := by
  simpa only [min_eq_right l,restricted t s] using h.trim k

theorem Shown.live (h : Shown v₀ u a) (t : On R a) :
    Present R a ↔ 0 < lo v₀ ∧ lo v₀ ≤ u := by
  constructor
  · rintro ⟨i,_,e⟩
    rw [← h.eq,cap] at e
    split at e
    next w =>
      refine ⟨?_,(h.data.small i e).trans w⟩
      exact (h.data.low.resolve_left fun z => e (z.2 i)).1
    exact False.elim (e rfl)
  · rintro ⟨p,l⟩
    have m := (h.data.low.resolve_left fun z => p.ne' z.1).2
    have r : a (lo v₀-1) ≠ 0 := by
      rw [← h.eq,cap,ite_eq_left (by omega)]; exact m
    exact ⟨_,t _ r,r⟩

theorem Shown.read (h : Shown v₀ u a) (A : Columns F) :
    readAt A (raw (vec v₀) u) = a := by rw [read_raw,h.eq]

theorem column (h : i ∈ V) (z : DP.Open R V A) (r : On R (A i)) :
    readAt A (direct F i) = A i := by
  change cap i (A i) = _
  exact restricted r (short_old z h)

theorem absent_zero (v : On R a) (t : ¬Present R a) : a = 0 := by
  ext i; exact by_contra fun e => t ⟨i,v i e,e⟩

end Back
end NR15.WP

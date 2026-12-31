import NR53.SeatsCost
import NR53.SumCode

/-! Forward and inverse position arrays. Composition, initialization and stable bounded-key sorting are all finite array operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows
open Finset Nested
variable {n m k b p i j r l s h t w : ℕ} {f g : Mem ℕ}
  {A B C : Finset ℕ} {u v : Mem Bool} {R : Mem (Mem Bool)}

abbrev Order := Mem ℕ × Mem ℕ

structure Valid (n : ℕ) (a : Order) : Prop where
  place : ∀ i < n, a.1 i < n
  axis : ∀ i < n, a.2 i < n
  back : ∀ i < n, a.2 (a.1 i) = i
  forth : ∀ i < n, a.1 (a.2 i) = i

variable {a z : Order}

def initial (n : ℕ) : Order := (tab 0 n id, tab 0 n id)

def comp (n : ℕ) (a z : Order) : Order :=
  (tab 0 n (fun i => z.1 (a.1 i)),tab 0 n (fun j => a.2 (z.2 j)))

def stable (n m : ℕ) (f : Mem ℕ) : Order :=
  let p := Seats.arrange n m f
  (p.2.1,tab 0 n (fun i => p.2.2 i - 1))

theorem Valid.initial (n : ℕ) : Valid n (Windows.initial n) := by
  constructor <;> intro i e <;> simp [Windows.initial,e]

theorem Valid.comp (d : Valid n a) (e : Valid n z) : Valid n (Windows.comp n a z) := by
  constructor <;> intro i h
  · simp only [Windows.comp,tab_in _ _ h]; exact e.place _ (d.place _ h)
  · simp only [Windows.comp,tab_in _ _ h]; exact d.axis _ (e.axis _ h)
  · simp only [Windows.comp,tab_in _ _ h,tab_in _ _ (e.place _ (d.place _ h)),
      e.back _ (d.place _ h),d.back _ h]
  · simp only [Windows.comp,tab_in _ _ h,tab_in _ _ (d.axis _ (e.axis _ h)),
      d.forth _ (e.axis _ h),e.forth _ h]

theorem stable_back (d : ∀ i < n, f i ≤ m) (y : i < n) :
    (stable n m f).2 (Seats.places f n m i) = i := by
  dsimp only [stable]
  rw [tab_in _ _ (Seats.bounded d y),Seats.inverse d y];omega

theorem Valid.stable (d : ∀ i < n, f i ≤ m) : Valid n (Windows.stable n m f) := by
  refine ⟨fun _ e => Seats.bounded d e,?_,fun _ e => stable_back d e,?_⟩
  · intro i h
    obtain ⟨l,a,rfl⟩ := Seats.cover d h
    rw [stable_back d a];exact a
  · intro i h
    obtain ⟨l,a,rfl⟩ := Seats.cover d h
    rw [stable_back d a];rfl

theorem Valid.inj (d : Valid n a) (x : i < n) (y : j < n) (e : a.1 i = a.1 j) :
    i = j := by rw [← d.back i x,e,d.back _ y]

end NR53.Windows

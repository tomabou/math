import FastLDMI.Pulse.Steps

/-! # Entrywise matrix operations with explicit cost -/
open Matrix LDMI
namespace FastLDMI.Pulse
variable {I J K : Type} {n : ℕ}

def cell (A : Matrix I J K) (i : I) (j : J) := do
  let r ← read A i
  read r j

@[simp] theorem cell_val (A : Matrix I J K) (i : I) (j : J) : (cell A i j).val = A i j := rfl
@[simp] theorem cell_time (A : Matrix I J K) (i : I) (j : J) : (cell A i j).time = 7 := rfl

def fill (u : Axis I) (v : Axis J) (p : I → J → Pulse K) := do
  let a ← tab u fun i => tab v (p i)
  ref (Matrix.of a)

theorem fill_val (u : Axis I) (v : Axis J) (p : I → J → Pulse K) :
    (fill u v p).val = Matrix.of fun i j => (p i j).val := rfl

theorem fill_time (u : Axis I) (v : Axis J) {p : I → J → Pulse K}
    (h : ∀ i j, (p i j).time ≤ n) :
    (fill u v p).time ≤ 6+u.len*(8+v.len*(n+4)) := by
  have e := tab_le u (p:=fun i => tab v (p i)) (fun i => tab_le v (h i))
  simp only [fill,bind_time,ref_time]; linarith

def flip (u : Axis I) (v : Axis J) (A : Matrix I J K) :=
  fill v u fun j i => cell A i j

@[simp] theorem flip_val (u : Axis I) (v : Axis J) (A : Matrix I J K) :
    (flip u v A).val = Aᵀ := rfl

theorem flip_time (u : Axis I) (v : Axis J) (A : Matrix I J K) :
    (flip u v A).time ≤ 6+v.len*(8+u.len*11) :=
  fill_time v u (n:=7) (fun _ _ => le_rfl)

end FastLDMI.Pulse

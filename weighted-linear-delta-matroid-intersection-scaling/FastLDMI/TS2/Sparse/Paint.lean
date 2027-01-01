import FastLDMI.TS2.Sparse.Multiply

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Sparse

open Compress Projection Refill
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r x : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)} {d : Axis V}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {ρ : Fin l → V} {α : V ≃ Fin n} {δ : MM.Bank}

variable {mix : Fin n → Fin l → K} {Z : Patch V K m}
    {W : Matrix V (Fin m) K}

def inside (d : Axis V) (e : Fin m → V) (π : V → Fin m) :=
  Pulse.mask d fun i => do
    let j ← read π i
    let x ← read e j
    Pulse.equal d x i

theorem inside_val (d : Axis V) (y : Function.LeftInverse π e) :
    (inside d e π).val = univ.image e := by
  ext i
  simp only [inside,Pulse.mask_val,Axis.mem_bits,bind_val,Pulse.equal,decide_eq_true_eq,
    Pulse.read,mem_image,mem_univ,true_and]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨j,rfl⟩
  rw [y j]

theorem inside_time (d : Axis V) (e : Fin m → V) (π : V → Fin m) :
    (inside d e π).time ≤ 4+d.len*15 :=
  Pulse.mask_le d (n:=11) fun _ => le_rfl

def choose {A : Type} (J : Finset V) (π : V → Fin m)
    (Y : Fin m → A) (W : V → Pulse A) (i : V) := do
  let u ← Pulse.bit J i
  test u (fun _ => do
    let j ← read π i
    read Y j) fun _ => W i

theorem choose_val {A : Type} (J : Finset V) (π : V → Fin m)
    (Y : Fin m → A) (W : V → Pulse A) (i : V) :
    (choose J π Y W i).val = if i ∈ J then Y (π i) else (W i).val := by
  simp only [choose,bind_val,test_val,Pulse.bit,decide_eq_true_eq,Pulse.read]

theorem choose_time {A : Type} (J : Finset V) (π : V → Fin m)
    (Y : Fin m → A) (W : V → Pulse A) (h : ∀ i, (W i).time ≤ 3) (i : V) :
    (choose J π Y W i).time ≤ 17 := by
  simp only [choose,bind_time,test_time,Pulse.bit,Pulse.read]
  specialize h i
  split <;> omega

end Sparse

end
end FastLDMI.TS2

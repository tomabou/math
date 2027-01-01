import FastLDMI.Global.Press.Filter

/-! # Ordinary rows only visit their nonzero source intervals -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Press
open Finder Finder.Heavy Finder.Shadow Pulse Delivery
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [DecidableEq K]
    {v : Axis V} {e : Axis U} {s : Slots V} {B : Matrix V V K}
    {m : Heavy.Machine V K} {u : Record V K} {q : V → ℤ} {a l : ℤ}
    {η f g : V → K} {k h p i j : V} {r : U} {γ n L : ℕ} {S : Finset ℕ}
    {δ : Bool} {x y : U → K} {w : Heavy.Band V K} {src : (V → K) → ℕ → K}
variable {D : Layout V U} (d : Placed D m) (o : Heavy.Core k p s f h u m src γ)
    (c : Heavy.Issued k s B f h q a u m γ)

def patches (s : Slots V) (q : V → ℤ) (m : Heavy.Machine V K) (i : V) :=
  if i ∈ m.special then none
  else some (m.bands.filter fun w => w.contains s q i)

def compileRows (v : Axis V) (s : Slots V) (q : V → ℤ) (m : Heavy.Machine V K) :=
  tab v fun i => do
    let l ← ref m.special
    let b ← Delivery.contains v i l
    test b (fun _ => ref none) (fun _ => do
      let a ← ref m.bands
      let z ← filterBands s q i a
      ref (some z))

theorem compileRows_val (v : Axis V) (s : Slots V) (q : V → ℤ) (m : Heavy.Machine V K) :
    (compileRows v s q m).val = patches s q m := by
  ext i
  simp [compileRows,tab_val,test_val,contains_ok,filter_val,patches]

theorem compileRows_le (v : Axis V) (s : Slots V) (q : V → ℤ) (m : Heavy.Machine V K) :
    (compileRows v s q m).time ≤
      4+v.len*(16+m.special.length*12+m.bands.length*43+4) := by
  apply tab_le
  intro i
  have := filter_le s q i m.bands
  have := contains_le v i m.special
  simp only [bind_time,test_time,ref_time,ref_val]
  split <;> omega

def sparse (w : List (Heavy.Band V K)) (z : ℕ → K) (i : V) :=
  roll w (addTerm z i) 0 fadd

theorem sparse_le (w : List (Heavy.Band V K)) (z : ℕ → K) (i : V) :
    (sparse w z i).time ≤ 3+w.length*24 :=
  roll_le (n:=15) (m:=3) _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)

include c in
theorem sparse_val (z : ℕ → K) (r : i ∉ m.special) :
    (sparse (m.bands.filter fun w => w.contains s q i) z i).val = offset m z i := by
  have b := fun w p => c.supported w p i r
  unfold offset
  clear c
  revert b
  induction m.bands with
  | nil => intro; rfl
  | cons w l ih =>
    intro b
    rw [List.map_cons,List.sum_cons,List.filter_cons]
    have t := ih (fun w p => b w (List.mem_cons_of_mem _ p))
    split
    · rw [← t]; rfl
    rename_i f
    have h : w.coeff i = 0 := by_contra fun g => f
      (decide_eq_true (b w List.mem_cons_self g))
    rw [t,h,zero_mul,zero_add]

end
end FastLDMI.Global.Press

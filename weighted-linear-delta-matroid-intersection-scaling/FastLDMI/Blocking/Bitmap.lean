import FastLDMI.Blocking.ArrayRun

/-! One destructive write per marked address after dense allocation.
No duplicate checks are needed. -/

namespace FastLDMI.Blocking.Emit
open LDMI Finset MM

variable {X A : Type} [DecidableEq X]
    {x y : X} {m n : ℕ} {a : Axis X}

def putBits (d : X → Bool) : List X → Result (X → Bool)
  | [] => ⟨d,2+1⟩
  | i::L =>
    let r := putBits d L
    ⟨Function.update r.value i true,2+2+2+r.cost+1+1⟩

theorem putBits_spec (L : List X) :
    (putBits (fun _ => false) L).value = (fun i => decide (i ∈ L.toFinset)) ∧
    (putBits (fun _ => false) L).cost = 3+8*L.length := by
  induction L with
  | nil => simp [putBits]
  | cons i L ih =>
    obtain ⟨v,c⟩ := ih
    constructor
    · funext j
      by_cases t : j = i
      · subst j; simp [putBits]
      simp [putBits,v,t]
    simp only [putBits,c,List.length_cons]
    omega

def bitmap [Fintype X] (a : Axis X) (L : List X) :=
  let d := fill a false (fun _ => ⟨false,1⟩)
  let v := putBits d.value L
  (⟨bits v.value,3+d.cost+2+v.cost⟩ : Result (Finset X))

theorem bitmap_spec [Fintype X] (a : Axis X) (L : List X) :
    (bitmap a L).value = L.toFinset ∧
    (bitmap a L).cost ≤ 16+8*a.len+8*L.length := by
  obtain ⟨v,c⟩ := fill_spec (n:=1) a false (fun _ => ⟨false,1⟩)
    (fun _ => false) (fun _ => rfl) (fun _ => le_rfl)
  obtain ⟨x,y⟩ := putBits_spec L
  simp only [bitmap,v,x,y]
  exact ⟨by ext; simp,by omega⟩

def finBits (L : List (Fin n)) :=
  let d := tabulate (.given n) (fun _ => (⟨false,1⟩ : Result Bool))
  let v := putBits d.value L
  (⟨v.value,1+d.cost+2+v.cost⟩ : Result (Fin n → Bool))

theorem finBits_spec (L : List (Fin n)) :
    (finBits L).value = (fun i => decide (i ∈ L.toFinset)) ∧
    (finBits L).cost ≤ 9+4*n+8*L.length := by
  obtain ⟨v,c⟩ := tabulate_spec (T:=1) (.given n) (fun _ => (⟨false,1⟩ : Result Bool))
    (fun _ => le_rfl)
  obtain ⟨x,y⟩ := putBits_spec L
  simp only [finBits,v,x,y]
  unfold loopCost at c
  exact ⟨trivial,by omega⟩

end FastLDMI.Blocking.Emit

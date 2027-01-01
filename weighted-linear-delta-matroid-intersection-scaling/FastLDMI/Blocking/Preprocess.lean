import FastLDMI.Blocking.RootTable

/-! A single costed pass from a frozen HI output to a fully prepared
root. The bound is quadratic up to logarithms whenever d² is of order w. -/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


open MM Emit

variable {w : ℕ} {axis : Axis (V T I R)} {L : List (Marked (V T I R))}
    {z : Stamp (V T I R)}

variable {B : Stock T I R K} {u : Family T I R K} {rr : Axis R} {j₀ : R}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}

variable [DecidableEq K] {e : V T I R ≃ Fin w}
    {state : Roster T I R K} {Z : List (Stamp (V T I R))}
variable {tt : Axis T} {m : ℕ} {s₀ : LocalTable T I R K m}

def preprocess (axis : Axis (V T I R)) (tt : Axis T) (rr : Axis R)
    (j₀ : R) (F : Frozen T I R K) (d : ℕ) :=
  let r := settle axis rr j₀ F d
  let v := rootTable axis tt r.value.1 j₀ F d r.value.2.1 r.value.2.2
  (⟨v.value,5+r.cost+4+8+v.cost⟩ : Result (Σ m, LocalTable T I R K m))

private theorem charge {x y w d : ℕ} (a : x ≤ 3000010*work w d)
    (b : y ≤ 125000*(w+1)^2*tariff w) :
    5+x+4+8+y ≤ 3200000*work w d := by
  have c : (w+1)^2*tariff w ≤ work w d :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have p := work_le w d
  rw [mul_assoc] at b
  have : 1 ≤ (w+1)^2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem preprocess_spec (axis : Axis (V T I R)) (tt : Axis T) (rr : Axis R)
    (j₀ : R) (v : F.Valid M d) (g : F.Grades d) :
    let y := preprocess axis tt rr j₀ F d
    Top M F d j₀ y.value.2 ∧ y.cost ≤ 3200000*work axis.len d := by
  obtain ⟨e,h,⟨P,f,q⟩,k⟩ := settle_spec axis rr j₀ v g
  obtain ⟨a,c⟩ := rootTable_spec axis tt (axisCode axis).value j₀ f q
  dsimp only [preprocess]
  rw [e,h]
  exact ⟨a,charge k c⟩

end
end FastLDMI.Blocking.Regions

import FastLDMI.Blocking.PostorderRun

/-! Setup and execution of the complete proper-shell list.
The root receives the final packet table and the same dense metadata. -/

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

def settle (axis : Axis (V T I R)) (rr : Axis R) (j₀ : R) (F : Frozen T I R K) (d : ℕ) :=
  let r := axisCode axis
  let v := stagesOf axis F.cuts
  let p := priceSheet axis d F.p v.value.1
  let c : Config T I R K axis.len :=
    ⟨axis,rr,r.value,j₀,F.A,F.used,v.value.1,p.value,d⟩
  let t := opening K axis d
  let y := process c t.value v.value.2
  (⟨(r.value,p.value,y.value),1+r.cost+1+2+v.cost+2+4+p.cost+3+9+2+t.cost+1+3+y.cost+2⟩ :
    Result ((V T I R ≃ Fin axis.len) × (V T I R → ℤ) × Roster T I R K))

def work (w d : ℕ) := ((w+1)^2+(d+1)^2*w)*tariff w

theorem work_le (w d : ℕ) : 64*(w+1)^2 ≤ work w d :=
  calc
    _ = (w+1)^2*64 := Nat.mul_comm ..
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right _ _) (tariff_ge w)

private theorem charge {r v p t y w d : ℕ}
    (a : r ≤ 22+23*w) (b : v ≤ 50*(w+1)^2) (c : p ≤ 40*(w+1)^2)
    (g : t ≤ 40+75*w) (h : y ≤ 3000000*work w d) :
     1+r+1+2+v+2+4+p+3+9+2+t+1+3+y+2 ≤ 3000010*work w d := by
  nlinarith [work_le w d]

theorem settle_spec (axis : Axis (V T I R)) (rr : Axis R) (j₀ : R)
    (v : F.Valid M d) (g : F.Grades d) :
    let y := settle axis rr j₀ F d
    y.value.1 = (axisCode axis).value ∧ y.value.2.1 = base F d ∧
    (∃ Q, Focus M F d Q univ ∧ Correct M F d Q y.value.2.2) ∧
    y.cost ≤ 3000010*work axis.len d := by
  have h : F.cuts.length ≤ axis.len := (cut_limit v g).trans axis.length_eq.ge
  obtain ⟨t,z,r⟩ := stages_spec axis F.cuts h
  obtain ⟨p,c⟩ := priceSheet_spec axis F d h
  obtain ⟨x,b⟩ := opening_spec K axis d
  obtain ⟨u,k⟩ := process_all axis rr (axisCode axis).value j₀ v g z
  rw [Nat.mul_assoc] at k
  have q := charge (d:=d) (axisCode_work axis) r c b k
  simp only [settle,t,x,p]
  exact ⟨trivial,trivial,u,q⟩

end
end FastLDMI.Blocking.Regions

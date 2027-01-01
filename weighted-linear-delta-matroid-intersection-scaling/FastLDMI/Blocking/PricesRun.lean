import FastLDMI.Blocking.CutQueue
import FastLDMI.Blocking.Band

/-! Cut charges, base grades and local times. One scan per physical
coordinate computes its base grade. A proper shell's clock is read
by scanning the same cut list at one chosen split tip. -/

namespace FastLDMI.Blocking.Emit
open LDMI Finset MM

variable {X A : Type} [DecidableEq X]
    {x y : X} {m n : ℕ} {a : Axis X}

def taxes (i : X) (k : ℕ) : List (Marked X) → Result ℤ
  | [] => ⟨0,2+1⟩
  | v::L =>
    let r := taxes i k L
    let y : ℤ := if i ∈ v.1.cut ∧ k ≤ v.1.count then (v.2:ℤ) else 0
    ⟨y+r.value,2+2+3+r.cost+2+2+1+1+1+1+1+1+1⟩

theorem taxes_spec (i : X) (k : ℕ) (v : CutList X) :
    let r := taxes i k (v.map tagged)
    r.value = (v.map fun e => if i ∈ e.1 ∧ k ≤ e.1.card then (e.2:ℤ) else 0).sum ∧
    r.cost ≤ 3+18*v.length := by
  induction v with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons c L ih =>
    obtain ⟨p,q⟩ := ih
    simp only [List.map_cons,taxes,p,List.sum_cons,List.length_cons]
    exact ⟨rfl,by omega⟩

end FastLDMI.Blocking.Emit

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

def adjust (x : V T I R) (p : ℤ) : Result ℤ :=
  match x with
  | .inr (.inr (.inr _)) => ⟨p,2+1+2+1+2+1⟩
  | _ => ⟨p-2,2+1+2+1+2+1⟩

def baseRun (d : ℕ) (p : V T I R → ℤ) (L : List (Marked (V T I R))) (x : V T I R) :=
  let q := taxes x 0 L
  let y := adjust x (p x + ((d:ℤ)-q.value))
  (⟨y.value,1+3+q.cost+1+1+1+1+2+y.cost⟩ : Result ℤ)

theorem base_spec (F : Frozen T I R K) (d : ℕ) (x : V T I R) :
    let r := baseRun d F.p (F.cuts.map tagged) x
    r.value = base F d x ∧ r.cost ≤ 22+18*F.cuts.length := by
  obtain ⟨v,c⟩ := taxes_spec x 0 F.cuts
  have u : (taxes x 0 (F.cuts.map tagged)).value = F.mass x := by
    simpa only [mass,Nat.zero_le,and_true] using v
  simp only [baseRun,u]
  constructor
  · rcases x with _|(_|(_|_)) <;>
      simp [adjust,base,Aux,tip,Frozen.level,Frozen.time]
  rcases x with _|(_|(_|_)) <;> simp only [adjust] <;> omega

def priceSheet (axis : Axis (V T I R)) (d : ℕ) (p : V T I R → ℤ)
    (L : List (Marked (V T I R))) :=
  fill axis 0 (baseRun d p L)

theorem priceSheet_spec (axis : Axis (V T I R)) (F : Frozen T I R K) (d : ℕ)
    (h : F.cuts.length ≤ axis.len) :
    let r := priceSheet axis d F.p (F.cuts.map tagged)
    r.value = base F d ∧ r.cost ≤ 40*(axis.len+1)^2 := by
  obtain ⟨a,b⟩ := fill_spec axis 0 (baseRun d F.p (F.cuts.map tagged)) (base F d)
    (fun i => (base_spec F d i).1) (fun i => (base_spec F d i).2)
  exact ⟨a,b.trans (by nlinarith)⟩

def localTime (d : ℕ) (L : List (Marked (V T I R))) (z : Stamp (V T I R)) (x : V T I R) :=
  let r := taxes x z.count L
  (⟨(d:ℤ)-r.value,1+3+r.cost+1+1⟩ : Result ℤ)

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}


theorem localTime_spec (f : Focus M F d P z.cut) (u : x ∈ z.cut) :
    let r := localTime d (F.cuts.map tagged) z x
    r.value = F.atCut d z.cut ∧ r.cost ≤ 9+18*F.cuts.length := by
  obtain ⟨v,c⟩ := taxes_spec x z.count F.cuts
  rw [z.correct] at v c
  simp only [localTime,z.correct,v,f.price u]
  exact ⟨trivial,by omega⟩

end
end FastLDMI.Blocking.Regions

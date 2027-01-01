import FastLDMI.Global.Cot.Pair

/-! # Reading and acting on the two raw orientations -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cot
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {i₁ i₂ : W}

variable {phase : Bool} {s₀ : Duo K} {A₀ A₁ : Matrix W W K}


abbrev Physical (V W K : Type) := Register V W K × Matrix W W K × Matrix W W K

def display (P : Input V K) (R₀ : Register V W K) (F₀ : Matrix W V K) : Physical V W K :=
  (R₀,Tape.table F₀ P.mat,(Tape.table F₀ P.mat)ᵀ)

def archive (phase : Bool) (v : Axis V) (h : V) (q : V → ℤ) (n : ℕ)
    (R₀ : Register V W K) := test phase
  (fun _ => do
    let x ← Spoke.newborn K v q h
    let _ ← ref x
    let _ ← ref false
    let e ← ref (Item.mk x none)
    Slate.record R₀ h n (some e))
  (fun _ => ref R₀)

theorem archive_val (phase : Bool) (v : Axis V) (h : V) (q : V → ℤ) (n : ℕ)
    (R₀ : Register V W K) : (archive phase v h q n R₀).val =
    if phase then addCell v R₀ h n q else R₀ := by
  simp [archive,test_val,record_val,addCell]

theorem archive_time (phase : Bool) (v : Axis V) (h : V) (q : V → ℤ) (n : ℕ)
    (R₀ : Register V W K) : (archive phase v h q n R₀).time ≤ 36+v.len*11 := by
  have := Slate.newborn_time (K:=K) v q h
  simp only [archive,test_time,ref_time,bind_time,record_time]
  split <;> omega

def change (phase : Bool) (ω : Axis W) (d : Depot.Grid V W) (mate : V → V)
    (h : V) (F : Matrix V V K) (A Z : Matrix W W K) := do
  let j ← Pulse.read mate h
  let a ← ref d.real
  let i ← Pulse.read a h
  let k ← Pulse.read a j
  let s ← coefficients phase F h j
  let X ← applyBlock ω i k s A
  let Y ← applyBlock ω i k s Z
  Pulse.join X Y

theorem change_ok (phase : Bool) (ω : Axis W) (d : Depot.Grid V W) (P : Input V K)
    (h : V) (F : Matrix V V K) (F₀ : Matrix W V K) :
    let G := if phase then rise d P h F F₀ else fall d P h F F₀
    (change phase ω d P.mate h F (Tape.table F₀ P.mat) (Tape.table F₀ P.mat)ᵀ).Ensures
      (· = (Tape.table G P.mat,(Tape.table G P.mat)ᵀ)) (205+ω.len*254) := by
  have a := apply_ok ω (d.real h) (d.real (P.mate h)) (chosen phase F h (P.mate h)) (Tape.table F₀ P.mat)
  have b := apply_ok ω (d.real h) (d.real (P.mate h)) (chosen phase F h (P.mate h)) (Tape.table F₀ P.mat)ᵀ
  constructor
  · simp only [change,bind_val,Pulse.read,ref_val,coefficients_val,a.1,b.1,table,transposed,Pulse.join]
    cases phase <;> rfl
  have x := a.2
  have y := b.2
  have z := coefficients_time phase F h (P.mate h)
  simp only [change,bind_time,bind_val,Pulse.read,ref_time,ref_val,coefficients_val,Pulse.join]
  omega

end
end FastLDMI.Global.Cot

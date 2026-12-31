import Rank2.Forest.Balanced
import Rank2.Prime.Provisioned

/-! Quadratic input normalization and anchoring of a prime chart.
Both choose their cell entries by fixed-size expressions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Internal Frag Scan
open Internal.Cut (SelectV PrimeReply)
open Internal.Star (TableW)
variable {m d h : ℕ} {K : Type} [Field K] {W : Cells m K}
    {i j k l o : Fin m} {p q : Fin m → Fin m} {r : Fin m → K} {c : K}
    {half : Bool} {g : Gauge K} {z : Fin d → K} {T : Tariff m} {E : Supply d m}

variable {A : Wire} {x : A K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {need : Bool} {n : ℕ}

namespace Outer
open Atomic

variable [DecidableEq K]


abbrev Entries (A : Wire) (m : ℕ) :=
  Fin m → Fin m → Fin 2 → Fin 2 → Code A Scalar

def tab (f : Entries A m) : Code A (TableW m) :=
  .tab fun i => .tab fun j => .tab fun u => .tab (f i j u)

theorem tab_ok {f : Entries A m}
    (hl : Low g h A x) (hc : ∀ i j u v, cap (f i j u v) ≤ 65536)
    (he : ∀ i j u v, val (f i j u v) x = W i j u v) :
    Billed T g h 1 (tab f) x W := by
  have hf := Cost.table (I := Fin m) (B := Table (Fin m) Star.Box) (v := W)
    (p := fun i => .tab fun j => .tab fun u => .tab (f i j u))
    (fun i => Cost.table (I := Fin m) (B := Star.Box) (v := W i)
      (p := fun j => .tab fun u => .tab (f i j u))
      (fun j => Cost.table (I := Fin 2) (B := Table (Fin 2) Scalar) (v := W i j)
        (p := fun u => .tab (f i j u))
        (fun u => Cost.table (I := Fin 2) (B := Scalar) (v := W i j u)
          (p := f i j u) (fun v => Atomic.cost hl (hc i j u v) (he i j u v)))))
  simp only [Fintype.card_fin] at hf
  apply Billed.first T hf _ (T.static (by decide))
  apply le_trans _ T.work
  unfold area allowance
  nlinarith [Nat.zero_le m,Nat.zero_le (m*m)]

def wash (d m : ℕ) : Entries (Cut.DenseRaw d m) m := fun i j u v =>
  let i' : SelectV (Cut.DenseRaw d m) m := .addr i
  let j' : SelectV (Cut.DenseRaw d m) m := .addr j
  if u = 0 then if v = 0 then
    (getP .snd i' j').add ((getR .snd j' j').sub (getP .snd j' j'))
    else (getQ .snd i' j').sub (getQ .snd j' j')
  else if v = 0 then getH .snd i' j' else getR .snd i' j'

def init (d m : ℕ) : Code (Cut.DenseRaw d m) (WeightInput d m) :=
  .pair (.seq .fst .fst) (tab (wash d m))

theorem init_ok (hi : Cut.Admissible g h z a C b) :
    Billed T g h 1 (init d m) (Cut.normalized z a C b) (z,clean (Rect.normal a C b)) := by
  have h₂ : Billed T g h 1 (tab (wash d m)) (Cut.normalized z a C b)
      (clean (Rect.normal a C b)) := by
    apply tab_ok hi.low
    · intro i j u v
      unfold wash
      dsimp only
      split_ifs <;> simp only [getP,getQ,getR,getH,box,Code.get,Code.atIdx,Code.add,Code.sub,cap] <;>
        decide
    intro i j u v
    rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;>
      rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl
    · rw [clean_P]; rfl
    · rw [clean_Q]; rfl
    · rw [clean_H]; rfl
    rw [clean_K]; rfl
  exact ((Cost.fst (B := Cut.Raw d m) (D := TableW m) hi.low.1 (Rect.normal a C b)).left.pair
    (show Cost _ _ _ _ _ _ from h₂)).weaken (Nat.zero_add _).le (max_le (T.wide ..) le_rfl)

def erase (i : Fin m) : Code (Source d m) Scalar :=
  .sub (.lit false) (getP (Scan.row d m) (.atIdx (non d m) i) (.addr i))

def bend (i : Fin m) : Code (Source d m) Scalar :=
  let Y := Scan.row d m
  let j := (nbr d m).atIdx i
  ((getP Y (.addr i) j).sub (getP Y (.read (non d m) j) j)).divide (getH Y (.addr i) j)

def entry (d m : ℕ) : Entries (Source d m) m := fun i j u v =>
  let Y := Scan.row d m
  let P := getP Y (.addr i) (.addr j)
  let Q := getQ Y (.addr i) (.addr j)
  let H := getH Y (.addr i) (.addr j)
  let R := getR Y (.addr i) (.addr j)
  if u = 0 then if v = 0 then (P.add (erase j)).sub (H.mul (bend i))
    else ((Q.add (P.mul (bend j))).sub ((bend i).mul R)).sub (((bend i).mul H).mul (bend j))
  else if v = 0 then H else (R.add (erase i)).add (H.mul (bend j))

theorem erase_ok (z : Fin d → K) (W : Cells m K) (p q : Fin m → Fin m) (i : Fin m) :
    val (erase i) ((z,W),p,q) = eraseOff W p i := by
  rw [erase,val_sub,val_false,zero_sub]
  rfl

theorem bend_ok (z : Fin d → K) (W : Cells m K) (p q : Fin m → Fin m) (i : Fin m) :
    val (bend i) ((z,W),p,q) = bendOff W p q i := by
  rw [bend,val_divide]
  rfl

theorem map_ok (hr : Ready g h z W) (p q : Fin m → Fin m) :
    Billed T g h 1 (tab (entry d m)) ((z,W),p,q) (reduced W p q) := by
  apply tab_ok (refs_low hr p q)
  · intro i j u v
    unfold entry
    dsimp only
    split_ifs <;> simp only [erase,bend,Scan.row,nbr,non,getP,getQ,getR,getH,box,Code.get,Code.atIdx,
      Code.add,Code.sub,Code.mul,Code.divide,cap] <;> decide
  intro i j u v
  rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;>
      rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl <;>
    simp only [entry,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false,
      val_add,val_sub,val_mul]
  · rw [erase_ok z W p q j,bend_ok z W p q i]; rfl
  · rw [bend_ok z W p q i,bend_ok z W p q j]
    change _ = Q (turn W (eraseOff W p) 0 (bendOff W p q)) i j
    rw [turn_Q,Pi.zero_apply,Pi.zero_apply,add_zero,sub_zero]
    rfl
  · rfl
  rw [erase_ok z W p q i,bend_ok z W p q j]
  rfl

def transform (d m : ℕ) : Code (Source d m) (Source d m) :=
  .pair (.pair (.seq .fst .fst) (tab (entry d m))) .snd

theorem transform_ok (hr : Ready g h z W) (p q : Fin m → Fin m) :
    Billed T g h 1 (transform d m) ((z,W),p,q) ((z,reduced W p q),p,q) := by
  have h₀ := refs_low hr p q
  have h₁ := (Cost.fst (B := WeightInput d m) (D := Refs m) hr.input (p,q)).left
  have h₂ := map_ok (T := T) hr p q
  have h₃ := Cost.snd (A := WeightInput d m) (B := Refs m) (z,W) h₀.2
  exact ((h₁.pair (show Cost _ _ _ _ _ _ from h₂)).pair h₃).weaken
    (by simp) (max_le (max_le (T.wide ..) le_rfl) (T.wide ..))

end Outer
end Rank2.Prime


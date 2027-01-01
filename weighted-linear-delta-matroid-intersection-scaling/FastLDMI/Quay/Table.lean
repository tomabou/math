import FastLDMI.Quay.Tip

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Quay
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom Basin
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}

variable {ρ : Seat a → K} {ξ : Stop V n → K}

variable {Q : V → ℤ} {e : Stop V n}

variable {W : Heap a n V K} {u : Event a n V K}
    {z : Suite d h q B A p H δ m l r k c N t o F j₀ v u₀ M W}


def table (d : Axis V) (a n : ℕ) (A : Site V K) (B : Matrix V V K)
    (U : List (TF.Entry V K)) (o : Many.Extended.Reply V K) := do
  let p ← Pulse.ref A.pivot
  let f ← Pulse.ref A.normal
  let z ← details a p U
  let g ← channels d n o B z
  let h ← query d n o f
  bank d z g h

include w
theorem table_ok (d : Axis V) :
    let y := table d a n A B (flat N) o
    y.val = Basin.cols a B A (flat N) F ∧
    y.time ≤ (c+260)*(a+1)*(a+n+d.len+1) := by
  have h := details_ok A.pivot (flat N) a
  rw [←w.volume] at h
  have l := channels_ok (w:=w) d
  have y := query_eq (w:=w) d (source (w:=w))
  simp only [table,Pulse.bind_time,Pulse.bind_val,Pulse.ref_time,Pulse.ref_val,h.1,l.1,y]
  refine ⟨funext fun e => tip_eq _ _ _ _ e,?_⟩
  have g := query_le (w:=w) d A.normal
  have u := bank_le d (cells a A.pivot (flat N))
    (wire B F (cells a A.pivot (flat N))) (Atoll.fresh F A.normal)
  have h₁ := h.2;have l₁ := l.2
  ring_nf at u g h₁ l₁ ⊢;omega

omit w [DecidableEq K] in
theorem hub_eq (B : Matrix V V K) (F : TF.Book V K n)
    (f : V → K) (Z : Fin a → TF.Cell V) (p : V) :
    tip B f Z (Stop.col F (.inr p)) = tip B f Z (Star.unitVec K p) := rfl


end
end FastLDMI.Quay

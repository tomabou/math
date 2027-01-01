import FastLDMI.Cove.Sense

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Cove
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom Basin Quay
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

variable {S : Finset (Seat a)} {E : List (Slot V K)}


def seen {α : Type} (v : Option α) := Pulse.cases v (fun _ => Pulse.ref false) (fun _ => Pulse.ref true)

def ask (d : Axis V) (p : V) (X : Atlas V K) (g : V → K) := do
  let U ← Pulse.ref X.U
  let o ← Pulse.ref X.o
  let t ← Pulse.ref X.Z
  let y ← Pulse.snd t
  let s ← Pulse.fst y
  let u ← sense d p U o g s
  seen u

include z
theorem oracle (b : blank (erased δ m A.zone) g) :
    let y := ask d p (Quay.full B A p N o W) g
    (y.val ↔ sees h B A.zone A.normal g) ∧
      y.time ≤ (senseFee k c+20)*(d.len+1) := by
  obtain ⟨x,y⟩ := sense_ok (z:=z) g false b
  simp only [ask,Pulse.bind_val,Pulse.bind_time,Pulse.snd,Pulse.fst,
    Pulse.ref_val,Pulse.ref_time,Quay.full,sheets]
  generalize eq : (sense d p (flat N) o g (page false B A N p W)).val = v' at *
  cases v' with
  | none =>
    refine ⟨⟨fun e => False.elim (Bool.false_ne_true e),fun j => False.elim (z.relay.quiet x j)⟩,?_⟩
    simp only [seen,Pulse.cases,Pulse.ref_time];ring_nf at y ⊢;omega
  | some i =>
    have t := (z.relay.checked (g:=g) (c:=i) x (standardOrder (a+2))).1.1
    exact ⟨⟨fun _ => ⟨_,t.1.sub,t.1.legal,t.2⟩,fun _ => rfl⟩,
      by simp only [seen,Pulse.cases,Pulse.ref_time];ring_nf at y ⊢;omega⟩

theorem lookup (b : u ∈ page true B A N p W) :
    (unpack d p (flat N) o u).val = Basin.read p F j₀ u₀ (standardOrder (a+2)) u ∧
    (unpack d p (flat N) o u).time ≤ rate k c * (r.length+1)*(d.len+1) := by
  obtain ⟨_,_,_,f,_⟩ := z.relay.visible (z.image d) b (standardOrder (a+2))
  exact unpack_ok (z:=z) f


end
end FastLDMI.Cove

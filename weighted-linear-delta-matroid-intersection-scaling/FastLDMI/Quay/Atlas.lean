import FastLDMI.Quay.Bind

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


def budget (k c : ℕ) := 2*c+Tree.port k+1200000000

include w in
theorem print_ok (d : Axis V) :
    let y := print d a n A B p δ m l N o (flat N)
    (∃ W, Suite d h q B A p H δ m l r k c N t o F j₀ v u₀ M W ∧
      y.val = sheets B A N p W) ∧ y.time ≤ budget k c * (r.length+1)*(d.len+1) := by
  obtain ⟨b,t⟩ := pack_ok (w:=w) d
  obtain ⟨z,z₁,z₂⟩ := bound (w:=w) d
  simp only [print,Pulse.bind_val,Pulse.bind_time,b]
  refine ⟨⟨_,z,z₁⟩,?_⟩
  unfold budget
  ring_nf at t z₂ ⊢;omega

def unload (b : Block V K) := do
  let r ← Pulse.ref b.o
  let p ← Pulse.ref r.pivot
  let a ← Pulse.ref r.api
  let u ← Pulse.join p a
  Pulse.ref (⟨u.1,u.2⟩ : TF.Entry V K)

def measure (x : TF.Entry V K) := do
  let a ← Pulse.ref x.api
  let b ← Pulse.ref a.width
  Pulse.plus b 1

def spread (N : List (Block V K)) := do
  let L ← Pulse.roll N unload [] Pulse.cons
  let a ← Pulse.roll L measure 0 Pulse.plus
  Pulse.join L a

omit [Fintype V] [DecidableEq V] [Field K] [DecidableEq K] in
theorem spread_ok (N : List (Block V K)) :
    (spread N).val = (flat N,width (flat N)) ∧
    (spread N).time ≤ 60*(width (flat N)+1) := by
  have u : (Pulse.roll N unload [] Pulse.cons).val = flat N := by
    rw [Pulse.roll_val,Loom.flat]
    induction N with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons,List.map_cons,ih];rfl
  have v (L : List (TF.Entry V K)) : (Pulse.roll L measure 0 Pulse.plus).val = width L := by
    rw [Pulse.roll_val]
    induction L with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons,width,ih];rfl
  have b : N.length ≤ width (flat N) := by
    clear u
    induction N with
    | nil => exact le_rfl
    | cons Z N ih =>
      change N.length+1 ≤ Z.o.api.width+1 + width (flat N)
      omega
  have g := Pulse.roll_le N (p:=unload) [] Pulse.cons (n:=12) (m:=5) (fun _ => le_rfl)
    (fun _ _ => le_rfl)
  have h := Pulse.roll_le (flat N) (p:=measure) 0 Pulse.plus (n:=7) (m:=3)
    (fun _ => le_rfl) (fun _ _ => le_rfl)
  rw [show (flat N).length = N.length by rw [Loom.flat,List.length_map]] at h
  simp only [spread,Pulse.bind_time,Pulse.bind_val,u,v,Pulse.join]
  exact ⟨trivial,by omega⟩


end
end FastLDMI.Quay

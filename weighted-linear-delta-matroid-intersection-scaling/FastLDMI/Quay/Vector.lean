import FastLDMI.Quay.Axes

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


def lookup {α : Type} {a : ℕ} (u : Fin a → α) (d : α) (i : ℕ) := do
  let r ← Pulse.restrict a i
  Pulse.cases r (fun _ => Pulse.ref d) (Pulse.read u)

theorem lookup_time {α : Type} (u : Fin a → α) (d : α) (i : ℕ) : (lookup u d i).time ≤ 14 := by
  simp only [lookup,Pulse.bind_time,Pulse.restrict_time,Pulse.restrict_val]
  split <;> simp [Pulse.cases,Pulse.ref,Pulse.read]

theorem lookup_val {α : Type} (u : Fin a → α) (d : α) (i : ℕ) (h : i < a) :
    (lookup u d i).val = u ⟨i,h⟩ := by
  rw [lookup,Pulse.bind_val,Pulse.restrict_val,dif_pos h]
  rfl

def expose {α : Type} (n : ℕ) (b : α) (l : List α) := do
  let v ← Pulse.vector l
  Pulse.tab (fin n) fun i => lookup v b i.val

theorem expose_ok {α : Type} (b : α) (f : Fin n → α) :
    (expose n b (List.ofFn f)).val = f ∧ (expose n b (List.ofFn f)).time ≤ 32*(n+1) := by
  refine ⟨?_,?_⟩
  · funext i
    rw [expose,Pulse.bind_val,Pulse.tab_val,Pulse.vector_val]
    exact (lookup_val _ _ _ (by simp)).trans ((List.get_ofFn f _).trans
      (congrArg f (Fin.ext rfl)))
  simp only [expose,Pulse.bind_time,Pulse.vector_time,List.length_ofFn]
  refine (Nat.add_le_add_left (Pulse.tab_le _ (n:=14) (fun i =>
    lookup_time _ _ _)) _).trans ?_
  rw [Axis.length_eq,Fintype.card_fin]
  omega

def values (n : ℕ) (o : Many.Extended.Reply V K) (g : V → K) := do
  let p ← Pulse.ref o.eval
  let l ← pay (p g)
  expose n 0 l

include w
theorem values_le (g : V → K) :
    (values n o g).time ≤ (c+38)*(n+1) := by
  have g₀ := w.good.time g
  rw [←w.toGrown.length] at g₀
  simp only [values,Pulse.bind_time,Pulse.ref_time,pay_time,Pulse.bind_val,
    Pulse.ref_val,pay_val,w.good.run]
  have h := (expose_ok (0:K) (fun i => g ⬝ᵥ (project (erased δ m t) F).arm i)).2
  ring_nf at g₀ ⊢;omega

theorem values_eq (h : blank (erased δ m t) g) :
    (values n o g).val = fun i => g ⬝ᵥ F.arm i := by
  simp only [values,Pulse.bind_val,Pulse.ref_val,pay_val,w.good.run,Shield.project_dot,
    Shield.drop_eq h,(expose_ok _ _).1]


end
end FastLDMI.Quay

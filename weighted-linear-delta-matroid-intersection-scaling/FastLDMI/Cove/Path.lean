import FastLDMI.Quay.Done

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


open Reef

def need (u : Event a n V K) (S : Finset (Seat a)) : Finset (Seat a) :=
  match u.key with
    | none => insert u.label.1.2 S
    | some _ => S

section
variable {I : Type} [Fintype I] [LinearOrder I] {b : I → V → K} {u₁ : I → Finset V}
    {M' : List (Band I V K)} {S : Finset I} {C : Board I K} {T : List (I × I)} {x : I × I}

omit [DecidableEq K] in
theorem trail (p : Stages h q B A g b u₁ M' s C) (t : Schedule M' T)
    (z : x ∈ T) (f : Two (cols C b g) S (cols C b g x.1) (cols C b g x.2)) :
    ∃ D, Virtual B b M' (insert x.2 S) D := by
  obtain ⟨X,m,y,i⟩ := (t.tags _).mp z
  obtain ⟨L,R,rfl⟩ := List.append_of_mem m
  rw [y] at f
  have a₀ := p.screen
  obtain ⟨D,u,_⟩ := render p.upper a₀.front p.aligned.split.1
    (a₀.reflect X.head) (a₀.reflect (Band.mem i))
    (a₀.bound X.head) (a₀.bound (Band.mem i)) f
  have z := (u.last i).pad R
  rw [List.append_assoc,List.singleton_append] at z
  exact ⟨_,z⟩

end

include z
theorem path (f : First (sig p v F g) u (page false B A N p W)) (O : Order (Seat a)) :
    ∃ D, Virtual B (place p v) (M.map band) (need u (recover O u).val) D := by
  obtain ⟨_,v₁⟩ := (z.relay.replay f O).1
  rcases (z.path.first (z.diagram.valid g) f v₁).2 with
    ⟨_,e,_,_,k,_,x⟩|⟨k,d,x,o'⟩
  · obtain ⟨D,y,_⟩ := (z.diagram.passed z.panel.aligned x).1
    rw [need,k];exact ⟨_,y⟩
  rw [need,k]
  obtain ⟨_,_,u,_⟩ := x
  exact trail (z.relay.stages d) z.tags (by rw [u];simp) o'.two


end
end FastLDMI.Cove

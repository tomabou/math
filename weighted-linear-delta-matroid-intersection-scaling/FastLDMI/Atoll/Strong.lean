import FastLDMI.Atoll.Line

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Atoll
open Arms Polar Port Gale Coast Star
open Arms.Portal Shoal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}

open Dag Stop
variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K} {d₀ : I → Finset V}
    {M L₀ N₀ : List (Band I V K)} {e e' : Stop V n} {a a' w : Finset I}
    {C : Board I K} {X₀ : Band I V K} {i₀ j₁ : I}

open Wave Reef
variable {p₀ k₀ : I} {U J : Finset I} {T : List (I × I)}
    {z : Stop V n → Column I K} {b : Stop V n → Bool}
    {W : List (Stop V n × Note I K)} {Z : Footer I K}
    {c : Cell (Stop V n) I K} {o : Order I}
    {u₀ : I → V → K} {x₀ : Column I K}

variable [DecidableEq K]


omit [DecidableEq K] in
theorem arm (u₀ : Panel h q B A p H l r M t m F j₀ v d₀)
    (j : i ∈ l) (v₁ : i ∈ s) (q₁ : Won h B A g s) :
    ∃ e : Stop V n, ok l e ∧ rank l e ≤ n + l.idxOf i ∧ ∃ a, Passes B A p M F v g e a := by
  have d : Shoal.read p F j₀ d₀ (.inr i) ∅ = {p,i} := by
    simp [Shoal.read,gather,part,fromArm,side]
  have t : More H l (Shoal.read p F j₀ d₀ (.inr i) ∅) s := by
    rw [d]
    refine ⟨fun x w a => (a (u₀.plan.tail.pair ((u₀.plan.fielding.mem _).mp j).1 w)).elim,?_⟩
    intro x y k
    obtain rfl|rfl := mem_insert.mp y |>.imp_right mem_singleton.mp
    · exact (((u₀.plan.fielding.mem _).mp k).2 rfl).elim
    exact ⟨_,v₁,j,le_rfl⟩
  obtain ⟨e,z,b,c,k,_⟩ := u₀.improve (e:=.inr i) j (Virtual.empty M) t q₁
  exact ⟨e,z,b,c,k⟩

structure Relay (h q : V → V) (B : Matrix V V K) (A : Site V K) (p : V)
    (H : Finset V) (l r : List V) (M : List (Band I V K)) (t : Finset V)
    (m : V → V) (F : Book V K n) (j₀ : Fin n → V) (v : I → V → K) (d₀ : I → Finset V)
    (C : Board I K) (J : Finset I) (p₀ k₀ : I) (z : Stop V n → Column I K)
    (U : Finset I) (b : Stop V n → Bool) (T : List (I × I))
    (W : List (Stop V n × Note I K)) (Z : Footer I K) : Prop where
  panel : Panel h q B A p H l r M t m F j₀ v d₀
  diagram : Diagram B A p M F v C J p₀ k₀ z
  path : Reef.Group C J p₀ k₀ (Reef.init k₀ U) z b W T Z
  order : W.map Prod.fst = line n l
  schedule : Schedule M T

def val (k : I) (v : I → V → K) (F : Book V K n) (g : V → K) :=
  score k (TF.row v g) (fresh F g)


end
end FastLDMI.Atoll

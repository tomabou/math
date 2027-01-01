import FastLDMI.Basin.Uniform

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Basin
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom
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


section
open Wave Reef
variable {I : Type} [Fintype I] [LinearOrder I] {J : Finset I}
    {U : List (Stop V n × Note I K)} {Z : Footer I K} {D : Board I K}
    {T : List (I × I)} {σ : Wave.State I} {α β : I}
    {e : Stop V n} {x : I → V → K} {z : Stop V n → Wave.Column I K}
    {b : Stop V n → Bool} {r : Reef.Cell (Stop V n) I K}

theorem scope (u : Reef.Group D J α β σ z b U T Z)
    (t : Uniform s Q x D)
    (a : ∀ e ∈ U.map Prod.fst, Uniform s Q (Function.update x β (Stop.col F e))
      (Wave.put D β (z e))) (v : r ∈ Reef.all false D U Z) :
    Scoped s Q (Atoll.rows β x F r) := by
  obtain ⟨_,_,g,w⟩ := u.path
  rcases List.mem_append.mp v with j|j
  · obtain ⟨⟨e,y⟩,o,m⟩ := List.mem_flatMap.mp j
    obtain ⟨b,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,_,_,c,_⟩ := g.member _ _ o
    have d := a _ (List.mem_map_of_mem (f:=Prod.fst) o)
    cases c with
    | made h =>
      refine Basin.linear d ?_
      intro q r
      exact r.probe h.probe k
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp j
  refine Basin.linear t ?_
  intro q r
  cases w with
  | stop _ h _ => exact r.series h m

end


end
end FastLDMI.Basin

import FastLDMI.Atoll.Relay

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

variable {y₀ : Relay h q B A p H l r M t m F j₀ v d₀ C J p₀ k₀ z U b T W Z}


namespace Relay
include y₀

theorem checked (q₁ : First (val k₀ v F g) c (Reef.all false C W Z)) (o : Order I) :
    Checked H l h B A g c (decoded p F j₀ d₀ c (recover o c).val) := by
  obtain ⟨_,v₁⟩ := (y₀.replay q₁ o).1
  have p' := y₀.panel
  have m₁ := p'.plan.fielding.row.long.tail
  rcases (y₀.path.first (y₀.diagram.valid g) q₁ v₁).2 with
    ⟨u,e,r,y,k,d,x⟩|⟨k,d,x,o'⟩
  · rw [y₀.order] at y
    have w : ok l e := mem_line.mp (by rw [y];simp)
    have fail (e' : Stop V n) (k : rank l e' < rank l e) :=
      y₀.diagram.refuted p'.aligned g e' (d _ (previous m₁ y k))
    obtain ⟨a,b⟩ := y₀.diagram.passed p'.aligned x
    constructor
    · rw [decoded,k]
      exact p'.best w a b (fun e _ => fail e)
    intro i j z s u h
    obtain ⟨e',_,m,a,q⟩ := arm p' j u h
    rw [barrier,k] at z
    exact fail e' (m.trans_lt z) a q
  constructor
  · rw [decoded,k]
    exact (y₀.stages d).first y₀.schedule x o' subset_union_left l
  intro i j _ s u h
  obtain ⟨e',w,m,a,q⟩ := arm p' j u h
  exact y₀.diagram.refuted p'.aligned g e' (d _ (by rw [y₀.order];exact mem_line.mpr w)) _ q

end Relay


end
end FastLDMI.Atoll

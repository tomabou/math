import FastLDMI.Atoll.Strong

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


def decoded (p : V) (F : Book V K n) (j₀ : Fin n → V) (d₀ : I → Finset V)
    (c : Cell (Stop V n) I K) (w : Finset I) :=
  match c.key with
    | .none => decode d₀ w c.label.1.2
    | .some e => Shoal.read p F j₀ d₀ e w

def barrier (l : List V) (c : Cell (Stop V n) I K) : ℕ :=
  match c.key with
    | .none => n+l.length
    | .some e => rank l e

def Checked (H : Finset V) (l : List V) (h : V → V) (B : Matrix V V K) (A : Site V K)
    (g : V → K) (c : Cell (Stop V n) I K) (s : Finset V) :=
  Best H l h B A g s ∧
    ∀ i ∈ l, n+l.idxOf i < barrier l c → ∀ t, i ∈ t → ¬Won h B A g t

namespace Relay
include y₀

theorem stages (v₁ : ∀ e ∈ W.map Prod.fst,
    Failed C z p₀ k₀ (TF.row v g) (fresh F g) e) :
    Stages h q B A g v d₀ M (H ∪ t) C := by
  have p' := y₀.panel
  have x := p'.plan
  exact ⟨x.calm,x.active,x.route,p'.ready,p'.aligned,y₀.diagram.screen,
    (y₀.diagram.valid g).paint.upper,
    p'.fail fun e n => y₀.diagram.refuted p'.aligned g e
      (v₁ e (y₀.order.symm ▸ mem_line.mpr n))⟩

theorem quiet (a : Hush (val k₀ v F g) (Reef.all false C W Z)) :
    ¬sees h B A.zone A.normal g := by
  obtain ⟨d,j⟩ := y₀.path.raw (y₀.diagram.valid g) a
  exact (y₀.stages d).silent y₀.schedule j

theorem replay (q₁ : First (val k₀ v F g) c (Reef.all false C W Z)) (o : Order I) :
    let w := recover o c
    (∃ a, Replay (symbols c.graph) c.label.2.stack ∅ 0 w.val a) ∧
    w.time ≤ 20000001*(Fintype.card I+1)^2 :=
  y₀.path.restore (y₀.diagram.valid g) q₁ o

end Relay


end
end FastLDMI.Atoll

import FastLDMI.Atoll.Restrict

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

variable {δ : Finset V} {ρ : I → K} {ξ : Stop V n → K}


open TJ
namespace Relay
include y₀

theorem silent (a : Image δ l v F U b) (j : blank δ g)
    (x : Hush (val k₀ v F g) (Reef.all true C W Z)) : ¬sees h B A.zone A.normal g := by
  obtain ⟨h₁,h₂⟩ := y₀.guard a j
  exact y₀.quiet (y₀.path.quiet h₁ h₂ x)

theorem leading (a : Image δ l v F U b) (j : blank δ g)
    (x : First (val k₀ v F g) c (Reef.all true C W Z)) :
    First (val k₀ v F g) c (Reef.all false C W Z) := by
  obtain ⟨h₁,h₂⟩ := y₀.guard a j
  exact y₀.path.leading h₁ h₂ x

theorem visible (a : Image δ l v F U b) (j : c ∈ Reef.all true C W Z)
    (o : Order I) :
    (recover o c).time ≤ 20000001*(Fintype.card I+1)^2 ∧
      ∃ g, blank δ g ∧ First (val k₀ v F g) c (Reef.all false C W Z) ∧
        Checked H l h B A g c (decoded p F j₀ d₀ c (recover o c).val) := by
  obtain ⟨x,k,g⟩ := (y₀.useful a).first j
  have b := y₀.leading a k g
  exact ⟨(y₀.replay b o).2,x,k,b,y₀.checked b o⟩

theorem first (a : Image δ l v F U b) (j : blank δ g)
    (x : First (val k₀ v F g) c (Reef.all true C W Z)) (o : Order I) :
    Checked H l h B A g c (decoded p F j₀ d₀ c (recover o c).val) :=
  y₀.checked (y₀.leading a j x) o

end Relay

def rows (k : I) (v : I → V → K) (F : Book V K n) (c : Cell (Stop V n) I K) :=
  TF.linear (match c.key with
    | .none => v
    | .some e => Function.update v k (col F e)) c.label.2.f

omit [Fintype I] [DecidableEq K] in
theorem dot_rows (g : V → K) (k : I) (v : I → V → K) (F : Book V K n) (c : Cell (Stop V n) I K) :
    g ⬝ᵥ rows k v F c = val k v F g c := by
  rw [rows,linear_dot]
  cases h : c.key <;> simp [val,Reef.score,h,feed,fresh,shift_row]


end
end FastLDMI.Atoll

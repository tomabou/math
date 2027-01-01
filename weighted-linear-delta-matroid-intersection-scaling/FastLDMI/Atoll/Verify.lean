import FastLDMI.Atoll.Diagram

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


namespace Diagram
variable (y₀ : Diagram B A p M F v C J p₀ k₀ z)
include y₀

theorem pass (u : Aligned M) (g : V → K) (e : Stop V n) (a : Finset I) :
    let D := view (symbols (Wave.put C k₀ (z e))) (Wave.next k₀ (TF.row v g) (fresh F g e))
    Two D a (D p₀) (D k₀) ↔ Passes B A p M F v g e a := by
  have b := y₀.check g e
  have s := Atoll.screen y₀.space (col F e) (z e) y₀.screen
  dsimp only [fresh] at b ⊢
  rw [←shift_row] at b ⊢
  obtain ⟨o,l,r,j,k⟩ := b
  constructor
  · intro d
    obtain ⟨D,y,h⟩ := TF.render (a:=a) o s u l r (fun j₁ _ => j j₁ (mem_univ _))
      (fun j₁ _ => k j₁ (mem_univ _)) d
    exact ⟨D,unshift y₀.space y,h⟩
  rintro ⟨D,y,h⟩
  exact (shift y₀.space _ y).two h o s u l r

theorem refuted (u : Aligned M) (g : V → K) (e : Stop V n)
    (d : Failed C z p₀ k₀ (TF.row v g) (fresh F g) e) (a : Finset I) :
    ¬Passes B A p M F v g e a :=
  fun y => d _ (subset_univ _) ((y₀.pass u g e _).mpr y)

theorem passed (u : Aligned M) (d : Hit C z p₀ k₀ (TF.row v g) (fresh F g) e a) :
    Passes B A p M F v g e a ∧ ∀ w, Passes B A p M F v g e w → Beats a w :=
  ⟨(y₀.pass u g e _).mp d.two,
    fun _ m => d.best _ (subset_univ _) ((y₀.pass u g e _).mpr m)⟩

end Diagram


end
end FastLDMI.Atoll

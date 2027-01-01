import FastLDMI.Arms.TJ.BuildMany.Fill

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace BuildMany

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s D : Finset V} {r : V → K} {j k : V}
    {C : V → V → K} {l : List V}
    {n c b f q : ℕ} {v : Fin n → V → K} {z : Fin n → Finset V}
    {L : List (Band (Fin n) V K)} {N : List (Loom.Block V K)}
    {J : V → Board (Fin n) K} {T : List (Fin n × Fin n)}
    {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : Fin n → Fin n → K} {S : Finset (Lane.Idx A (Fin n))}
    {a₀ : A} {a : Finset (Fin n)} {axis : Axis A}
    {W : List (Label (Lane.Idx A (Fin n)) K)}
    {o : Order (Lane.Idx A (Fin n))} {mask : ℕ → Bool}
    {F G : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

open Lane Loom Queue

variable {x : V} {P : List (Site V K)} {y : Many.Extended.Reply V K} {k u : ℕ}
open Gather

theorem panel_bound {i j k l a : ℕ} (p : i ≤ 50*(n+1))
    (q : j ≤ (c+150)*(n+1)^2)
    (r : k ≤ 100*(n+1)^2)
    (u : l ≤ (c+100)*(n+1)*a+3) :
    i+j+k+l+n*4+20 ≤ Many.bill (c+500) n a := by
  unfold Many.bill
  ring_nf at q r u ⊢
  omega

theorem panel_time [DecidableEq K] (u : Links h B s D m c v z 0 N L) :
    (panel d B s D m x l C N n).time ≤ Many.bill (c+500) n (x::l).length := by
  obtain ⟨_,a,y⟩ := u.reference
  have e := a.end_eq
  rw [zero_add,← y.width_eq] at e
  have t := mount_bound N
  rw [e] at t
  exact panel_bound t (u.setup_bound (A:=⟨s,x,0⟩)) (u.open_time (d:=d)) (fee_le u C _)

def installFee := steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.write,.read,.read,.jump,.read,
      .write,.write,.read,.read,.read,.write,.write]

theorem merge_bound {n a x y : ℕ} (g : x ≤ Many.bill (c+500) n a)
    (e : y ≤ Many.bill 20000000 n a) :
    x+y+installFee ≤ Many.bill (c+20000600) n a := by
  simp only [installFee,steps,List.length_cons,List.length_nil]
  unfold Many.bill at g e ⊢
  ring_nf at g e ⊢
  omega

end BuildMany

end
end FastLDMI.Arms.TJ

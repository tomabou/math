import FastLDMI.Dune.Seed

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dune
open Arms Polar Port Gale Coast Arms.TJ
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u d H δ : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {k₀ n n' n₁ n₂ : ℕ} {v : Axis V}
open Coordinates Dag Scalar

variable [DecidableEq K]

open Loom
variable {N₀ : List (Block V K)} {c : ℕ} {w : Many.Extended.Solver V K}
    {o : Many.Extended.Reply V K} {F : TF.Book V K n} {j₀ : Fin n → V}


theorem plant_ok (v : Axis V) (k : ℕ) (e : Many.Extended.Serves w k c)
    (x : Input h q B A p H δ m l r k) :
    let y := plant v k w e.det (l,r,h,q,B,A,p,H,δ,m)
    (∃ n, ∃ F : TF.Book V K n, ∃ j₀, Grown h q B A p H δ m l r k c
      y.val.1 y.val.2.1 y.val.2.2 F j₀) ∧ y.time ≤ bill k c * (v.len+1)*(r.length+1) := by
  obtain ⟨N,t,n,d,a,b⟩ := run v k x
  have c₀ := Nat.le_of_add_left_le a.size
  obtain ⟨P,i,j⟩ := a
  obtain ⟨o,⟨u,f,g⟩,n',F,j₀,x₁,x₂,x₃,x₄⟩ :=
    e.solve (i.many x.pins) (c₀.trans x.size)
  have k₀ := Begin.run d f
  obtain ⟨a,b₁⟩ := Pulse.call_run (p:=Begin v k w) (x:=(l,r,h,q,B,A,p,H,δ,m))
    (det (w:=w) v _ e.det) ([],∅,empty V K) k₀
  simp only [plant,a,b₁]
  refine ⟨⟨_,_,_,x,⟨P,i,j⟩,x₁,x₂,?_,x₄⟩,?_⟩
  · intro Q y
    apply x₃ Q (fun x _ y' _ => y x (mem_univ _) y' (mem_univ _))
    intro i _ j _ w k _ z
    have := y _ (mem_univ _) _ (mem_univ _) w
    have := y _ (mem_univ _) _ (mem_univ _) z
    omega
  have y := (Spoke.sizes x.fielding.row v).2.2
  rw [List.length_cons] at y
  have t₁ : t.card+1+l.length ≤ v.len+1 := by omega
  have t₂ : t.card+1 ≤ r.length+1 := by omega
  have t₃ := g.trans (Nat.mul_le_mul (Nat.mul_le_mul_left c t₂) t₁)
  simp only [steps,List.length_cons,List.length_nil,bill]
  ring_nf at b t₃ ⊢;omega

variable (a₀ : Grown h q B A p H δ m l r k₀ c N₀ t o F j₀)
include a₀

theorem Grown.length : n = t.card := by simpa [erased] using a₀.book.count

theorem Grown.left : TF.width (flat N₀) + n ≤ r.length :=
  (a₀.length.symm ▸ a₀.firm.size)

theorem Grown.many : Many.Input q B t δ m l B := by
  obtain ⟨_,w,_⟩ := a₀.firm
  exact w.many a₀.pins


end
end FastLDMI.Dune

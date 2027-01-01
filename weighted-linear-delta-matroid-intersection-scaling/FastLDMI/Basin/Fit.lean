import FastLDMI.Basin.Pad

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


/-- All ordinary test positions still refer to the actual child
procedures, including suppressed labels. -/
structure Fit (h q : V → V) (B : Matrix V V K) (A : Site V K) (p : V)
    (H δ : Finset V) (m : V → V) (l r : List V) (k c : ℕ)
    (N : List (Block V K)) (t : Finset V) (o : Many.Extended.Reply V K)
    (F : TF.Book V K n) (j₀ : Fin n → V)
    (v : Fin a → V → K) (u₀ : Fin a → Finset V)
    (M : List (TF.Band (Fin a) V K)) : Prop extends
    Dune.Grown h q B A p H δ m l r k c N t o F j₀ where
  plan : Coast.Plan h q B A p H l r (TF.sites M) t
  links : Links q B univ δ m (Tree.port k) v u₀ 0 N M

theorem fit (w : Dune.Grown h q B A p H δ m l r k c N t o F j₀)
    (x : a = TF.width (flat N)) :
    ∃ v u₀ M, Fit (a:=a) h q B A p H δ m l r k c N t o F j₀ v u₀ M := by
  obtain ⟨P,z,y⟩ := w.firm
  obtain ⟨M,v,u,rfl,b⟩ := Links.prepare y (n:=a) (l:=0) (by omega)
  exact ⟨_,_,_,w,z,b⟩

namespace Fit
variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}
include w
theorem panel : Shoal.Panel h q B A p H l r (M.map band) t m F j₀ (place p v) (pad u₀) := by
  refine ⟨by rw [sites];exact w.plan,?_,aligned w.links.aligned,w.book⟩
  intro Y k
  obtain ⟨X,m,rfl⟩ := List.mem_map.mp k
  exact inlet (w.links.ready _ m) p

theorem march : March q B (A.zone \ (H ∪ t)) (TF.sites M) ∅ := Dune.trim w.plan

theorem volume : a = TF.width (flat N) := by
  obtain ⟨_,u,g⟩ := w.links.reference
  rw [g.width_eq,←u.end_eq,zero_add]

theorem count : a+n ≤ r.length := w.volume.symm ▸ w.toGrown.left

end Fit


end
end FastLDMI.Basin

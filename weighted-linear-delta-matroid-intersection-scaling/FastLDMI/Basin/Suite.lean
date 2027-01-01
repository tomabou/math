import FastLDMI.Basin.Scope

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


abbrev Heap (a n : ℕ) (V K : Type) := Reef.Package (Stop V n) (Seat a) K
abbrev Event (a n : ℕ) (V K : Type) := Reef.Cell (Stop V n) (Seat a) K

def data (d : Axis V) (a n : ℕ) (A : Site V K) (B : Matrix V V K) (p : V)
    (δ : Finset V) (m : V → V) (l : List V) (N : List (Block V K))
    (o : Many.Extended.Reply V K) (F : TF.Book V K n) :
    Reef.Data (Stop V n) (Seat a) K :=
  let C := close a B A (flat N) p
  (C,lights C,hub a,gap a,live d δ m a N,cols a B A (flat N) F,visible o,
    Atoll.line n l,(setup a B A (flat N)).result.2.map pair)

structure Suite (d : Axis V) (h q : V → V) (B : Matrix V V K) (A : Site V K) (p : V)
    (H δ : Finset V) (m : V → V) (l r : List V) (k c : ℕ)
    (N : List (Block V K)) (t : Finset V) (o : Many.Extended.Reply V K)
    (F : TF.Book V K n) (j₀ : Fin n → V)
    (v : Fin a → V → K) (u₀ : Fin a → Finset V)
    (M : List (TF.Band (Fin a) V K)) (W : Heap a n V K) : Prop extends
    Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M where
  order : W.1.map Prod.fst = Atoll.line n l
  path : Reef.Group (close a B A (flat N) p) (lights (close a B A (flat N) p))
    (hub a) (gap a) (Reef.init (gap a) (live d δ m a N))
    (cols a B A (flat N) F) (visible o) W.1 ((setup a B A (flat N)).result.2.map pair) W.2

theorem Fit.compile (w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M)
    (d : Axis V) (g : Order (Seat a)) :
    let w := Reef.compile g (data d a n A B p δ m l N o F)
    Suite d h q B A p H δ m l r k c N t o F j₀ v u₀ M w.val ∧
    w.time ≤ 1000000000*(r.length+1)*(d.len+1) := by
  have z := Atoll.nodup_line (n:=n) w.fielding.row.long.tail
  obtain ⟨u,j,y⟩ := Reef.compile_ok g w.diagram.dock
    (show live d δ m a N ⊆ univ.erase (gap a) from room _)
    (fun e _ => w.diagram.light e) (visible o) z w.tags.small
  refine ⟨⟨w,u,j⟩,y.trans ?_⟩
  rw [Fintype.card_fin,Atoll.line,List.length_append,List.length_map,
    List.length_map,List.length_finRange]
  have y := (Spoke.sizes w.fielding.row d).2.2
  rw [List.length_cons] at y
  have b := w.count
  have e : a+2+1 ≤ 3*(r.length+1) := by omega
  have f : a+2+1+(n+l.length) ≤ 3*(d.len+1) := by omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ e) f).trans (by ring_nf;omega)


end
end FastLDMI.Basin

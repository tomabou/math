import FastLDMI.Basin.Suite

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

variable {W : Heap a n V K} {u : Event a n V K}
    {z : Suite d h q B A p H δ m l r k c N t o F j₀ v u₀ M W}


def page (b : Bool) (B : Matrix V V K) (A : Site V K) (N : List (Block V K))
    (p : V) (W : Heap a n V K) :=
  Reef.all b (close a B A (flat N) p) W.1 W.2

def norm (p : V) (v : Fin a → V → K) (F : TF.Book V K n) (u : Event a n V K) :=
  Atoll.rows (gap a) (place p v) F u

def sig (p : V) (v : Fin a → V → K) (F : TF.Book V K n) (g : V → K) :=
  Atoll.val (gap a) (place p v) F g

def read (p : V) (F : TF.Book V K n) (j₀ : Fin n → V) (u₀ : Fin a → Finset V)
    (O : Order (Seat a)) (u : Event a n V K) :=
  Atoll.decoded p F j₀ (pad u₀) u (Reef.recover O u).val

namespace Suite
include z

theorem relay :
    Atoll.Relay h q B A p H l r (M.map band) t m F j₀ (place p v) (pad u₀)
      (close a B A (flat N) p) (lights (close a B A (flat N) p))
      (hub a) (gap a) (cols a B A (flat N) F)
      (live d δ m a N) (visible o) ((setup a B A (flat N)).result.2.map pair) W.1 W.2 :=
  ⟨z.panel,z.diagram,z.path,z.order,z.tags⟩

theorem priced (y : Colors B univ Q) (x : Mono A.zone Q A.normal)
    (m₁ : u ∈ page false B A N p W) : Scoped A.zone Q (norm p v F u) := by
  refine scope z.path (z.fixed y x) ?_ m₁
  intro e n
  rw [z.order] at n
  exact z.extra y x (Atoll.mem_line.mp n)

theorem useful : Reef.Useful (blank δ) (sig p v F) (page true B A N p W) :=
  z.relay.useful (z.image d)

theorem dim : W.1.length = n+l.length ∧ a+W.1.length+1 ≤ d.len := by
  have e := congrArg List.length z.order
  simp only [Atoll.line,List.length_map,List.length_append,List.length_finRange] at e
  have x := z.count
  have y := (Spoke.sizes z.fielding.row d).2.2
  rw [List.length_cons] at y
  omega

theorem mass (b : Bool) : Reef.mass (page b B A N p W) ≤ 120*(d.len+1) := by
  have y := z.path.mass_bound
  rw [Fintype.card_fin] at y
  have := z.dim
  cases b
  · exact y.trans (by omega)
  exact (Reef.mass_le z.path.sub).trans (y.trans (by omega))

end Suite


end
end FastLDMI.Basin

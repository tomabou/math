import FastLDMI.Global.Vault.Use

/-! # Height of a stored branch -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Vault
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}


def depth (A : Node V K) :=
  A.scope.sup fun i => (Path.line i A.scope A.hub A.tree).length

theorem within_depth (p : i ∈ C) (t : Twig V K) (q : V → ℤ) (h : V) :
    (Path.line i C h t).length ≤ depth ⟨C,h,q,t⟩ :=
  Finset.le_sup (f:=fun j => (Path.line j C h t).length) p

theorem depth_child (p : i ∈ sons C x.m) :
    depth (family C x.m x.q a i) < depth ⟨C,h,q,.fork l φ x a⟩ := by
  obtain ⟨j,y,m⟩ := exists_mem_eq_sup (part C x.m i)
    (show (part C x.m i).Nonempty from ⟨i,childAt p⟩)
    (fun j => (Path.line j (part C x.m i) i (a i)).length)
  have z := within_depth (mem_part.mp y).1 (.fork l φ x a) q h
  rw [Path.line,List.length_cons,(mem_part.mp y).2] at z
  exact Nat.lt_of_succ_le (by rw [depth,family]; dsimp;rw [m];exact z)

theorem path_length (m : Match D A B₁) (u : Live Q B₁) (p : i ∈ A.scope) :
    (Path.line i B₁.scope B₁.hub B₁.tree).length =
    (Path.line i A.scope A.hub A.tree).length := by
  induction m with
  | point | pair => rfl
  | @fork C h q r l φ ψ x y a a' s z f ih =>
    obtain ⟨_,k⟩ := live_surface u
    have t := source k (i:=i) (show i ∈ C from p)
    have v := ih _ t (u.child t).1 (mem_part.mpr ⟨p,(z.parts i p).symm⟩)
    simp only [Path.line,List.length_cons]
    rw [← z.parts i p]
    exact congrArg Nat.succ v

theorem depth_match (m : Match D A B₁) (u : Live Q B₁) :
    depth B₁ = depth A := by
  exact Finset.sup_congr m.scope.symm fun i p => path_length m u p

end
end FastLDMI.Global.Vault

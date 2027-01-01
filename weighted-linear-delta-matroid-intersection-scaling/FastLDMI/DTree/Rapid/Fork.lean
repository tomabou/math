import FastLDMI.DTree.Rapid.Charge
import FastLDMI.DTree.Rapid.Relay

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

variable [DecidableEq K] {W : Window (Slots T I R) K} {s : Finset (Slots T I R)}

/-! # One internal node of the bisection tree -/

abbrev Solver (g : V → I) (T R K : Type) :=
  List I → Window (Slots T I R) K → Replies g K → Result (Replies g K)

def Served (p : Online.Layout g T R) (a : Heads g) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) (d w : Finset I) (post : Post g K)
    (fee : Fee g K) (l : List I) (r : Replies g K) (c : Slots.Chart g T K R)
    (Z : LDMI.Mat (Slots T I R) K) (U : ℝ) (x : Result (Replies g K)) :=
  ∃ c₁ Z₁, Pass p a E F B d w post l r c Z x.value c₁ Z₁ ∧
    (x.cost:ℝ) ≤ U*(tax p.slots.len (mass g l) l.length:ℝ) +
      ∑ i ∈ l.toFinset, fee i (x.value i)

def Works (p : Online.Layout g T R) (a : Heads g) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) (d : Finset I) (post : Post g K)
    (fee : Fee g K) (ask : Children g K) (n : ℕ) (U : ℝ) (f : Solver g T R K) :=
  ∀ {w c Z l W r}, l.length ≤ n → l.Nodup →
    Slots.Valid a E F B d w c (signals r) Z → Window.Agrees W (sites p l) Z →
    Needs p d w c post fee ask r l →
    Served p a E F B d w post fee l r c Z U (f l W r)

def fork (p : Online.Layout g T R) (g₀ : Kernels) (f : Solver g T R K) : Solver g T R K :=
  fun l W r =>
    let y := bisect l
    let x := f y.value.fst W r
    let z := cross p g₀ l y.value.fst (y.value.left p) W x.value
    let b := f y.value.snd z.value x.value
    ⟨b.value,y.cost+x.cost+z.cost+b.cost+steps [
      .read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.jump,.read,.read,.read,.read,.read,.write]⟩

theorem fork_ok {f : Solver g T R K}
    (h : MM.Realizes g₀ ε S T' C D) (sc : Density C D ε p.slots.len U)
    (ih : Works p a E F B d post fee ask n U f)
    (u : 2 ≤ l.length) (v : l.length ≤ n+1) (nd : l.Nodup)
    (x₀ : Slots.Valid a E F B d w c (signals r) Z)
    (e : W.Agrees (sites p l) Z) (q : Needs p d w c post fee ask r l) :
    Served p a E F B d w post fee l r c Z U (fork p g₀ f l W r) := by
  let y := (bisect l).value
  let x := f y.fst W r
  let z := cross p g₀ l y.fst (y.left p) W x.value
  let b := f y.snd z.value x.value
  obtain ⟨_,i,_,k⟩ := y.progress u
  obtain ⟨a₀,b₀,d₀⟩ := List.nodup_append.mp (y.eq ▸ nd : (y.fst ++ y.snd).Nodup)
  have dis : y.fst.Disjoint y.snd := fun _ e t => d₀ _ e _ t rfl
  have q' : Needs p d w c post fee ask r (y.fst++y.snd) := y.eq ▸ q
  obtain ⟨c₁,Z₁,o₁,t₁⟩ := ih (show y.fst.length ≤ n by omega) a₀ x₀ (Window.smaller e (y.left p))
    (fun j m => q' j (List.mem_append_left _ m))
  have s : mass g y.fst ≤ mass g l := (Nat.le_add_right ..).trans (y.add g).ge
  obtain ⟨o,t⟩ := cross_ok h sc (y.left p) nd s e x₀.alt o₁.valid.alt o₁.pivot
  obtain ⟨c₂,Z₂,o₂,t₂⟩ := ih (show y.snd.length ≤ n by omega) b₀ o₁.valid
    (Window.smaller o (y.right p)) (o₁.next dis q')
  have k₀ : Pass p a E F B d w post l r c Z b.value c₂ Z₂ := by
    have k := o₁.append dis o₂
    exact y.eq.symm ▸ k
  refine ⟨c₂,Z₂,k₀,?_⟩
  have t₀ := y.charge sc.large u t₁ t t₂
  rw [Pass.fees dis fee o₂] at t₀
  have sum := congrArg (fun v : List I => ∑ i ∈ v.toFinset, fee i (b.value i)) y.eq
  exact t₀.trans (add_le_add le_rfl sum.ge)

end Rapid

end
end FastLDMI.DTree

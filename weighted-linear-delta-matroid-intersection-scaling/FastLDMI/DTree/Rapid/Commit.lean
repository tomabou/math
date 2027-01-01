import FastLDMI.DTree.Rapid.Fit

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

/-! # Materializing the final chart once for downstream reads -/

open Arms.Finish

def allIndices (v : Index V) : Result (Index (univ : Finset V)) :=
  v.filter (· ∈ (univ : Finset V)) (fun _ => ⟨true,steps [.write]⟩) (fun _ => by simp)

omit [DecidableEq V] in
theorem all_ok (v : Index V) : (allIndices v).value.len = v.len ∧
    (allIndices v).cost ≤ 7+11*v.len := by
  refine ⟨by simp [Index.length],?_⟩
  exact v.filter_cost (· ∈ (univ : Finset V)) (fun _ => ⟨true,steps [.write]⟩)
    (fun _ => by simp) (n:=1) (fun _ => le_rfl)

def unclip (v : Index V) (A : LDMI.Mat (univ : Finset V) K) : Result (LDMI.Mat V K) :=
  v.table fun i j => ⟨A ⟨i,mem_univ _⟩ ⟨j,mem_univ _⟩,steps [.read,.read,.read,.read,.write]⟩

omit [DecidableEq K] in
theorem unclip_ok (v : Index V) (Z : LDMI.Mat V K) :
    (unclip v (clip univ Z)).value = Z ∧ (unclip v (clip univ Z)).cost ≤ 25*(v.len+1)^2 :=
  v.table_spec _ Z (fun _ _ => rfl) (k:=5) (fun _ _ => le_rfl)

def commit (p : Online.Layout g T R) (g₀ : Kernels) (l : List I)
    (Z : LDMI.Mat (Slots T I R) K) (r : Replies g K) : Result (Pack (Slots T I R) K) :=
  let y := allIndices p.slots
  let x := remake p g₀ y.value l (subset_univ _) (.full Z) r
  let b := unclip p.slots x.value
  let u := Buffer.start p.slots b.value
  ⟨u.value,y.cost+x.cost+b.cost+u.cost+steps [
    .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
    .read,.write,.read,.read,.jump,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.jump,.read,.read,.read,.read,.write]⟩

private theorem commit_cost {a b c d : ℕ} (p : 1 ≤ U) (q : m ≤ n)
    (u : a ≤ 7+11*n) (e : (b:ℝ) ≤ U*(redo n m n:ℝ))
    (t : c ≤ 25*(n+1)^2) (d₀ : d ≤ 18+8*n) :
    ((a+b+c+d+30:ℕ):ℝ) ≤ U*((2000*(n+1)^2:ℕ):ℝ) := by
  have y : (a+c+d+30) + redo n m n ≤ 2000*(n+1)^2 := by
    unfold redo
    linarith only [u,t,d₀,Nat.pow_le_pow_left (Nat.succ_le_succ q) 2,
      Nat.zero_le n,Nat.zero_le (n^2)]
  have e' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr y) (zero_le_one.trans p)
  rw [Nat.cast_add,mul_add] at e'
  have b₀ := (add_le_add (units p (le_refl (a+c+d+30))) e).trans e'
  rw [← Nat.cast_add] at b₀
  convert b₀ using 2
  omega

theorem commit_ok (h : MM.Realizes g₀ ε S T' C D) (sc : Density C D ε p.slots.len U)
    (o : mass g l ≤ p.slots.len) (a : Alt Z) (b : Alt Z₁)
    (u : Pivot (spray p r l Z) (swaps T R l) Z₁) :
    (commit p g₀ l Z r).value = Pack.plain Z₁ ∧
    ((commit p g₀ l Z r).cost:ℝ) ≤ U*((2000*(p.slots.len+1)^2:ℕ):ℝ) := by
  obtain ⟨v,t₀⟩ := all_ok p.slots
  obtain ⟨x,t₁⟩ := remake_ok h sc (allIndices p.slots).value (subset_univ _)
    (W:=.full Z) (fun _ _ _ _ => rfl) a b u
  obtain ⟨y,t₂⟩ := unclip_ok p.slots Z₁
  obtain ⟨z,t₃⟩ := Buffer.start_ok p.slots Z₁
  dsimp only [commit]
  rw [x,y]
  rw [v] at t₁
  exact ⟨z,commit_cost sc.large o t₀ t₁ t₂ t₃⟩

end Rapid

end
end FastLDMI.DTree

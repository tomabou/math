import FastLDMI.DTree.Rapid.Light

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

open Arms.Finish
variable {A : LDMI.Mat (Slots T I R) K} {z : Heads g} {ψ : R → V} {H : ℝ}

/-! # One heavy consultation and a balanced light pass -/

theorem propose_ok (h : MM.Realizes g₀ ε S T' C D) (sc : Density C D ε p.slots.len U)
    (o : Index (Axes T I)) (t : Alt E) (q : Alt B)
    (m : A = Slots.read a E F B (deck T K z ψ))
    (s : Quiet a (atoms K z) d) (k : j ∈ d)
    (u : IsUnit (table a (atoms K z) E F B).det) :
    let y := propose o p g₀ a z E F B j d A (dummy K z)
    y.value = test a (atoms K z) E F B j ∧
    (y.cost:ℝ) ≤ startFee U p.slots.len 0 (Fintype.card T+2*d.card) +
      termCost o.len (p.rows j).len := by
  let x := start p g₀ d A (dummy K z)
  let y := extract o x.value.2 d ∅ (arm T j)
  obtain ⟨_,e,h₁,_,h₂⟩ := Rapid.boot (r:=dummy K z) h sc t q (models z ψ) m s u
  have a₁ : arm T j ∈ window T d := (arm_mem d j).mpr k
  obtain ⟨r,e₁⟩ := extract_ok o t q e a₁
  rw [h₁,List.length_nil] at e₁
  change y.value = DTree.clip d (((table a (atoms K z) E F B)⁻¹).col (arm T j)) at r
  have w := inspect_ok o a z E F B j (p.rows j) y.value
  refine ⟨w.1.trans ?_,?_⟩
  · rw [r,question_clip s F (clip_solution s t q u a₁).1]; rfl
  have r' : y.cost+(inspect o a z E F B j (p.rows j) y.value).cost+28 ≤
      termCost o.len (p.rows j).len := by
    change y.cost ≤ _ at e₁
    unfold termCost
    nlinarith only [e₁,w.2]
  change ((x.cost+y.cost+(inspect o a z E F B j (p.rows j) y.value).cost+28:ℕ):ℝ) ≤ _
  rw [show ∀ i k m : ℕ, i+k+m+28 = i+(k+m+28) by omega]
  exact (Nat.cast_add _ _).le.trans (add_le_add h₂ (Nat.cast_le.mpr r'))

def chain (o : Index (Axes T I)) (p : Online.Layout g T R) (g₀ : Kernels)
    (a z : Heads g) (ψ : R → V) (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K)
    (j : I) (d : Finset I) (l : List I) (A : LDMI.Mat (Slots T I R) K)
    (r : Replies g K) (ask : Children g K) :=
  let f := propose o p g₀ a z E F B j d A r
  let y := ask j f.value
  let x := reload p a z ψ E F B j y.value.ray A
  let t := Rapid.light p g₀ d x.value (Function.update r j y.value) ask l
  (⟨t.value,f.cost+y.cost+x.cost+t.cost+steps [.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.write,.read,
    .read,.read,.read,.read,.read,.read,.jump,.write]⟩ : Result (State g T K R))

theorem chain_ok (h : MM.Realizes g₀ ε S T' C D) (sc : Quote C D ε p.slots.len U H)
    (o : Index (Axes T I)) (t : Alt E) (q : Alt B)
    (m : A = Slots.read a E F B (deck T K z ψ))
    (s : Quiet a (atoms K z) d) (k : j ∈ d)
    (u : IsUnit (table a (atoms K z) E F B).det)
    (nd : l.Nodup) (e : l.toFinset = d.erase j)
    (ps : ∀ i ≠ j, ∀ x, ψ (p.lookup i x) = x.val)
    (rs : ∀ i ∈ d, Pays post fee ask i (dummy K z i)) :
    let y := chain o p g₀ a z ψ E F B j d l A (dummy K z) ask
    Consequence a z E F B d (d.erase j) post p.slots.len y.value ∧ y.value.table.patches = [] ∧
    (y.cost:ℝ) ≤ chainFee H p.slots.len (Fintype.card V) 0 o.len (p.rows j).len
      (Fintype.card T) d.card l.length + ∑ i ∈ d, fee i (y.value.replies i) := by
  let r := dummy K z
  let f' := propose o p g₀ a z E F B j d A r
  let y := ask j f'.value
  let x := reload p a z ψ E F B j y.value.ray A
  let r' := Function.update r j y.value
  let z' := Rapid.light p g₀ d x.value r' ask l
  obtain ⟨v,r₀⟩ := Rapid.propose_ok h sc.inflated o t q m s k u
  have n : f'.value ≠ 0 := by rw [show f'.value = _ from v]; exact test_ne t q u j
  obtain ⟨e₁,e₂,r₁⟩ := rs j k f'.value n (by
    rw [show f'.value = _ from v]
    exact test_hit t q u j)
  have u' : IsUnit (table a (signals r') E F B).det := by
    unfold r'
    rw [signals_set]
    have w : ∀ i ≠ j, atoms K z i = Function.update (signals r) j y.value.ray i :=
      fun i n => (Function.update_of_ne n _ _).symm
    apply (update_iff w t q u).mpr
    rw [Function.update_self,← v]
    exact e₂
  obtain ⟨e₃,r₂⟩ := reload_ok p a z ψ t q F j y.value.ray m
  have a₀ := models_swap (models (T:=T) (K:=K) z ψ) j y.value.ray
  have a₁ : signals r' = Function.update (atoms K z) j y.value.ray := signals_set _ _ _
  rw [← a₁] at a₀
  have o : mass g l ≤ p.slots.len := fit (ψ:=ψ) nd (fun i m =>
    ps i (mem_erase.mp (e ▸ List.mem_toFinset.mpr m : i ∈ d.erase j)).1)
  obtain ⟨v₀,w₀,s₀,j₀,r₃⟩ := Rapid.light_ok (post:=post) (fee:=fee) (ask:=ask) h sc t q a₀ e₃
    (by rw [a₁]; exact quiet_update s k _) u' nd o (fun i w => by
      obtain ⟨e,n⟩ := mem_erase.mp (e ▸ List.mem_toFinset.mpr w : i ∈ d.erase j)
      refine ⟨offered_swap (offered z (ps i e)) _ _,n,?_⟩
      rw [show r' i = r i from Function.update_of_ne e _ _]
      exact rs i n)
  have h₀ : z'.value.replies j = y.value :=
    (w₀ j (by rw [← List.mem_toFinset,e];simp)).trans (Function.update_self ..)
  refine ⟨⟨?_,?_,by rw [← e]; exact s₀⟩,j₀,?_⟩
  · intro i a
    change post i (z'.value.replies i)
    by_cases i' : i = j
    · subst i; rw [h₀]; exact e₁
    exact v₀ i (List.mem_toFinset.mp (e.symm ▸ mem_erase.mpr ⟨i',a⟩))
  · intro i a
    exact (w₀ i (by rw [← List.mem_toFinset,e]; simp [a])).trans
      (Function.update_of_ne (show i ≠ j from fun p => a (p.symm ▸ k)) _ _)
  change ((f'.cost+y.cost+x.cost+z'.cost+43:ℕ):ℝ) ≤
    chainFee H _ _ _ _ _ _ _ _ + ∑ i ∈ d, fee i (z'.value.replies i)
  rw [← add_sum_erase _ _ k,h₀,chainFee]
  rw [e] at r₃
  change (f'.cost:ℝ) ≤ _ at r₀
  change (y.cost:ℝ) ≤ fee j y.value at r₁
  have r₂' : (x.cost:ℝ) ≤ ((45+(64+118*(p.rows j).len)*p.slots.len:ℕ):ℝ) :=
    Nat.cast_le.mpr r₂
  change (z'.cost:ℝ) ≤ _ + ∑ i ∈ d.erase j, fee i (z'.value.replies i) at r₃
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
  have o' : 0 ≤ debit H p.slots.len (Fintype.card V) 0 l.length :=
    mul_nonneg (zero_le_one.trans sc.large) (Nat.cast_nonneg _)
  linarith only [r₀,r₁,r₂',r₃,o']

end Rapid

end
end FastLDMI.DTree

import FastLDMI.Blocking.Pipe.Tier.ChordProbe

/-! # Path extraction by scanning a single class -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}

open Numeric Numeric.Power
variable {δ : ℕ} {α β : Type} {R : Finset I} {xs : List I}


/-- Keep a linked list of successful row indices. The current column
is passed by reference. Each step reads the membership bit and at
most one scalar of this column. -/
def descend (δ : ℕ) (A : I → I → K) (H : Finset I) :
    List I → (I → K) → Result (List I)
  | [],_ => ⟨[],readNode 0 + produce 1⟩
  | i::xs,x =>
    if i ∈ H then
      let z := inspect δ x i
      if z.value = 0 then
        let y := descend δ A H xs x
        ⟨y.value,readNode 2 + fetch1 + test1 + callWith 3 + z.cost +
          test1 + callWith 5 + y.cost + produce 1⟩
      else
        let y := descend δ A H xs (A i)
        ⟨i::y.value,readNode 2 + fetch1 + test1 + callWith 3 + z.cost +
          test1 + fetch1 + callWith 5 + y.cost + formNode 2 + produce 1⟩
    else
      let y := descend δ A H xs x
      ⟨y.value,readNode 2 + fetch1 + test1 + callWith 5 + y.cost + produce 1⟩

theorem descend_cost (δ : ℕ) (A : I → I → K) (H : Finset I) (xs : List I) (x : I → K) :
    (descend δ A H xs x).value.length ≤ xs.length ∧
    (descend δ A H xs x).cost ≤ 4 + xs.length*(160*(δ+1)) := by
  induction xs generalizing x with
  | nil => simp only [descend,List.length_nil,zero_mul];scalar_charges
  | cons i xs ih =>
    have b := inspect_cost δ x i
    have v := ih x
    have q := ih (A i)
    simp only [descend,List.length_cons,Nat.add_mul,one_mul]
    split
    · split <;> simp only [List.length_cons] <;> scalar_charges
    scalar_charges

theorem descend_ok (tri : Tri A) (s : U ⊆ L \ S) (ord : xs.Pairwise (· > ·))
    (full : xs.toFinset = U) :
    Path A S (U ∩ H) x (descend δ A H xs x).value.toFinset := by
  intro v
  have go (l : List I) (x : I → K) (o : l.Pairwise (· > ·))
      (part : l ⊆ xs) (cover : ∀ i ∈ U ∩ H, x i ≠ 0 → i ∈ l)
      (below : ∀ i ∈ l, ∀ j ∈ U, j < i → j ∈ l) :
      Climb (Route.tagged S A v) (U ∩ H) (Route.offer x)
        (descend δ A H l x).value.toFinset := by
    induction l generalizing x with
    | nil =>
      apply Climb.stop
      intro i m
      by_contra! h
      exact List.not_mem_nil (cover i m h)
    | cons i is ih =>
      obtain ⟨last,rest⟩ := List.pairwise_cons.mp o
      have tail : ∀ a ∈ is, ∀ j ∈ U, j < a → j ∈ is := fun a e j f y =>
        (List.mem_cons.mp (below a (.tail _ e) j f y)).resolve_left (y.trans (last _ e)).ne
      have sub : is ⊆ xs := fun _ u => part (.tail _ u)
      rw [descend]
      by_cases m : i ∈ H
      · rw [if_pos m]
        dsimp only
        rw [inspect_value]
        split
        next z =>
          exact ih x rest sub (fun j n h => (List.mem_cons.mp (cover j n h)).resolve_left
            (by rintro rfl;exact h z)) tail
        next z =>
          have w : i ∈ U := full ▸ List.mem_toFinset.mpr (part List.mem_cons_self)
          rw [List.toFinset_cons]
          refine Climb.step (i:=i) ⟨mem_inter.mpr ⟨w,m⟩,z,?_⟩ ?_
          · intro j n h
            rcases List.mem_cons.mp (cover j n h) with rfl|h'
            · exact le_rfl
            exact (last _ h').le
          have h : Route.tagged S A v i = Route.offer (A i) := by
            exact if_neg (mem_sdiff.mp (s w)).2
          rw [h]
          refine ih (A i) rest sub ?_ tail
          intro j n h
          have t : j < i := lt_of_not_ge (fun e => h (tri i j e))
          exact (List.mem_cons.mp (below i List.mem_cons_self j (mem_inter.mp n).1 t)).resolve_left t.ne
      rw [if_neg m]
      exact ih x rest sub (fun j n h => (List.mem_cons.mp (cover j n h)).resolve_left
        (by rintro rfl;exact m (mem_inter.mp n).2)) tail
  exact go xs x ord (.refl _) (fun i n _ => List.mem_toFinset.mp (full.symm ▸ (mem_inter.mp n).1))
    (fun _ _ _ m _ => List.mem_toFinset.mp (full.symm ▸ m))

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord

import NR15.Root.Fulfilled

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

/-- A subfamily of the steps may retain a specified credit. -/
theorem debit_path (budget : ℕ → ℕ) (score : I → ℕ)
    (u : ∀ i < n, budget (i+1) ≤ budget i)
    (e : Set.InjOn e₀ G₀) (a : ∀ k ∈ G₀, e₀ k < n)
    (p : ∀ k ∈ G₀, budget (e₀ k+1) + score k ≤ budget (e₀ k)) :
    budget n + ∑ k ∈ G₀, score k ≤ budget 0 := by
  let d := fun i => budget i - budget (i+1)
  have z (m) (b : m ≤ n) : budget m + ∑ i ∈ range m, d i = budget 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have := u m b
      have := ih (by omega)
      unfold d at *
      omega
  have y : ∑ k ∈ G₀, score k ≤ ∑ i ∈ range n, d i := by
    calc
      _ ≤ ∑ k ∈ G₀, d (e₀ k) := sum_le_sum (fun i q => by
        have := p _ q; unfold d; omega)
      _ = ∑ k ∈ G₀.image e₀, d k := (sum_image e).symm
      _ ≤ _ := sum_le_sum_of_subset (by
        intro i m
        obtain ⟨k,y,rfl⟩ := mem_image.mp m
        exact mem_range.mpr (a k y))
  exact (Nat.add_le_add_left y _).trans_eq (z n le_rfl)

theorem choose_lights (keep : Mem Bool) (x : Sheet F) (i : ℕ) (L : Log F) :
    x.lights (chosen keep i L) ≤ x.lights L := by
  induction L generalizing i with
  | nil => exact le_rfl
  | cons t L ih =>
    rw [chosen]
    have := ih (i+1)
    split <;> simp only [lights,List.map_cons,List.sum_cons] at * <;> omega

theorem choose_length (keep : Mem Bool) (i : ℕ) (L : Log F) :
    (chosen keep i L).length ≤ L.length := by
  induction L generalizing i with
  | nil => exact le_rfl
  | cons t L ih =>
    rw [chosen]
    have := ih (i+1)
    split <;> simp only [List.length_cons] <;> omega

theorem choose_exclude (a : L = P₁ ++ e :: Q₁)
    (t : keep (i+P₁.length) = false) :
    chosen keep i L = chosen keep i P₁ ++ chosen keep (i+P₁.length+1) Q₁ := by
  rw [a,choose_append,chosen,t]
  rfl

theorem skip_black (a : L = P₁ ++ e :: Q₁)
    (t : keep (i+P₁.length) = false) (w : Stops θ P₁)
    (q : route θ e.1 ≠ 0) (h : Stops θ Q₁) :
    x.lights (chosen keep i L) ≤ x.lights (Sheet.dark θ L) := by
  rw [choose_exclude a t,lights_append,a,Sheet.dark,List.filter_append,List.filter_cons]
  have z (L : Log F) (y : Stops θ L) : L.filter (fun e => decide (route θ e.1 = 0)) = L :=
    List.filter_eq_self.mpr (fun _ m => decide_eq_true (y _ m))
  rw [z _ w,z _ h,ite_eq_right (by simpa using q),lights_append]
  exact Nat.add_le_add (choose_lights ..) (choose_lights ..)

theorem choose_raise (keep : Mem Bool) (i : ℕ) (L : Log F) (P : Finset ℕ) :
    chosen keep i (raises P L) = raises P (chosen keep i L) := by
  induction L generalizing i with
  | nil => rfl
  | cons e L ih =>
    unfold raises at *
    simp only [List.map_cons,chosen,ih]
    split <;> rfl

theorem chosen_known (p : Sheet.Known x.named L) (keep : Mem Bool) (i : ℕ) :
    Sheet.Known x.named (chosen keep i L) := by
  induction L generalizing i with
  | nil => exact p
  | cons e L ih =>
    have u := ih (fun _ m => p _ (.tail _ m)) (i+1)
    rw [chosen]
    split
    · intro t m
      rcases List.mem_cons.mp m with rfl|r
      · exact p _ List.mem_cons_self
      exact u _ r
    exact u

end NR15.Root.Loom

import NR15.Root.Reclaim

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

theorem choose_count (keep : Mem Bool) (L : Log F) :
    (chosen keep 0 L).length + ((range L.length).filter fun i => !keep i).card = L.length := by
  induction L using List.reverseRecOn with
  | nil => simp [chosen]
  | append_singleton L e ih =>
    rw [choose_append,List.length_append,List.length_append,List.length_singleton,range_add_one,filter_insert,
      zero_add,chosen]
    cases h : keep L.length
    · simp only [ite_false,Bool.false_eq_true,Bool.not_false,ite_true,
        card_insert_of_notMem (show L.length ∉ ((range L.length).filter fun i => !keep i) by simp),chosen,List.length_nil]
      omega
    simp only [ite_true,Bool.not_true,Bool.false_eq_true,ite_false,List.length_cons,chosen,List.length_nil]; omega

theorem split_count (G : Finset I) (e : I → ℕ) (M : Mem (Wires.Principal F)) :
    (G.filter fun i => !(M (e i)).1).card + (G.filter fun i => (M (e i)).1).card = G.card := by
  rw [card_filter,card_filter,← sum_add_distrib]
  calc
    _ = ∑ _i ∈ G, 1 := sum_congr rfl (fun i _ => by cases h : (M (e i)).1 <;> simp [h])
    _ = _ := by simp

theorem exceptional (G : Finset I) (e : I → ℕ) (M : Mem (Wires.Principal F)) (χ : I → Bool) :
    (G.filter fun i => (M (e i)).1).card =
      (∑ i ∈ G, ((M (e i)).1 && decide (χ i = false)).toNat) +
      (∑ i ∈ G, ((M (e i)).1 && decide (χ i = true)).toNat) := by
  rw [card_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases h : (M (e i)).1 <;> cases r : χ i <;> simp [h,r]

theorem count_loss (v : Stack.Lists g₁ (G₀.image e₀)) (e : ∀ k ∈ G₀, (H₀ (e₀ k)).2.1 < L.length)
    (p : Set.InjOn (fun k => (H₀ (e₀ k)).2.1) G₀) :
    (chosen (remaining g₁ H₀) 0 L).length + G₀.card =
      L.length + (G₀.filter fun i => (H₀ (e₀ i)).1).card := by
  have y : ((range L.length).filter fun i => !remaining g₁ H₀ i) = selected G₀ e₀ H₀ := by
    ext i
    have g : i ∈ selected G₀ e₀ H₀ → i ∈ range L.length := by
      intro a
      obtain ⟨k,t,rfl⟩ := mem_image.mp a
      exact mem_range.mpr (e _ (mem_filter.mp t).1)
    by_cases z : i ∈ selected G₀ e₀ H₀
    · have t := Bool.eq_false_iff.mpr (fun h => (remaining_spec v H₀ i).mp h z)
      simp only [mem_filter,z,t,g z,Bool.not_false,and_self]
    simp [z,(remaining_spec v H₀ i).mpr z]
  have q := choose_count (remaining g₁ H₀) L
  rw [y,selected,card_image_of_injOn (p.mono (filter_subset _ _))] at q
  have := split_count G₀ e₀ H₀
  omega

end NR15.Root.Loom

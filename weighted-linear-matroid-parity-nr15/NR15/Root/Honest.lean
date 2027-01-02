import NR15.Root.Medals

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

theorem Record.tint (r : Record K owner f W k₀ a b q₁ u₀)
    (z : Wires.Correct e₀ χ price n W Z₀.1)
    (t : ¬u₀.1) (d : u₀.2.2.2 ≠ 0) :
    Wires.Mono χ (χ k₀) q₁ ∧ Wires.Priced price (price k₀) q₁ := by
  have p := r.correction t
  have c (i) (m : emitted W ⟨_,r.length⟩ i ≠ 0) :
      χ i = Wires.palette Z₀.1 u₀.2.1 ∧ price i = Wires.rates Z₀.1 u₀.2.1 :=
    ⟨z.color _ r.length i m,z.cost _ r.length i m⟩
  obtain ⟨k,v⟩ := c k₀ r.valid.seen
  have h (i) (m : q₁ i ≠ 0) : emitted W ⟨_,r.length⟩ i ≠ 0 := by
    have e : i ≠ k₀ := fun u => m (u.symm ▸ p.clear)
    rw [p.row,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simpa [axis,e,e.symm] using mul_ne_zero d m
  exact ⟨fun i m => (c i (h i m)).1.trans k.symm,fun i m => (c i (h i m)).2.trans v.symm⟩

def Holding (K : Matrix I I F) (owner : I → I) (f : I → F)
    (G : Finset I) (e : I → ℕ) (W : Sequence I F) (q : I → I → F)
    (M : Mem (Wires.Principal F)) :=
  ∀ i ∈ G, ∃ a b, Record K owner f W i a b (q i) (M (e i))

theorem Holding.index (t : Holding K owner f G₀ e₀ W q₀ H₀)
    (i) (m : i ∈ G₀) : (H₀ (e₀ i)).2.1 < W.length :=
  let ⟨_,_,v⟩ := t i m
  v.length

theorem Holding.vanish (t : Holding K owner f G₀ e₀ W q₀ H₀)
    (m : i < W.length) (p : i ∉ selected G₀ e₀ H₀)
    (l : k₀ ∈ G₀) (z : (H₀ (e₀ k₀)).1 = false) : W[i].1 k₀ = 0 := by
  obtain ⟨_,_,v⟩ := t _ l
  apply v.only ⟨i,m⟩
  intro g
  exact p (mem_image.mpr ⟨_,mem_filter.mpr ⟨l,by simp [z]⟩,g.symm⟩)

def Within (e : I → ℕ) (G : Finset I) (M : Mem (Wires.Principal F))
    (u : Bool) (χ : I → Bool) (mem : Mem F) (g : I → F) :=
  ∀ j, (j ∉ G ∨ (M (e j)).1 = true) → Lit u (χ j) → mem (e j) = g j

theorem Within.pad (p : Within e₀ G₀ H₀ u χ mem g) :
    ∃ g', (∀ j, Lit u (χ j) → mem (e₀ j) = g' j) ∧
      ∀ y : I → F, (∀ k ∈ G₀, (H₀ (e₀ k)).1 = false → y k = 0) →
        g' ⬝ᵥ y = g ⬝ᵥ y := by
  let z := fun j => if j ∉ G₀ ∨ (H₀ (e₀ j)).1 = true then g j else mem (e₀ j)
  refine ⟨z,fun j l => ?_,fun y d => ?_⟩
  · unfold z
    split
    next h => exact p _ h l
    rfl
  apply Finset.sum_congr rfl
  intro i _
  unfold z
  split
  · rfl
  next h =>
    push Not at h
    rw [d _ h.1 (Bool.eq_false_iff.mpr h.2),mul_zero,mul_zero]

end NR15.Root.Loom

import FastLDMI.Armed.Toll

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}

abbrev Charge (V K : Type) := Finset V → V → (V → K) → ℤ

open Small
variable {G H : Charge V K} {τ : Twig V K} {t : ℕ}

def tally (G : Charge V K) (C : Finset V) (h : V) : Twig V K → ℤ
  | .point => 0
  | .pair _ _ => 0
  | .fork _ f x a => G C h f +
    ∑ j ∈ sons C x.m, tally G (part C x.m j) j (a j)

def total (G : Charge V K) (C : Finset V) (x : Store V K) :=
  ∑ j ∈ sons C x.m, tally G (part C x.m j) j (x.nodes j)

theorem tally_zero (a : ∀ E ⊆ C, ∀ h f, G E h f = 0) (h : V) (τ : Twig V K) :
    tally G C h τ = 0 := by
  induction τ generalizing C h with
  | point | pair => rfl
  | fork l f b A ih =>
    rw [tally,a C (Subset.refl ..),zero_add]
    exact sum_eq_zero fun j _ => ih j (fun E g => a E (g.trans (smaller ..))) _

theorem tally_congr (a : ∀ E ⊆ C, ∀ h f, G E h f = H E h f) (h : V) (τ : Twig V K) :
    tally G C h τ = tally H C h τ := by
  induction τ generalizing C h with
  | point | pair => rfl
  | fork l f b A ih =>
    rw [tally,tally,a C (Subset.refl ..)]
    exact congrArg _ (sum_congr rfl fun j _ => ih j (fun E g => a E (g.trans (smaller ..))) _)

theorem tally_add (G H : Charge V K) (C : Finset V) (h : V) (τ : Twig V K) :
    tally (G+H) C h τ = tally G C h τ + tally H C h τ := by
  induction τ generalizing C h with
  | point | pair => simp [tally]
  | fork l f b A ih =>
    simp only [tally,ih,sum_add_distrib,Pi.add_apply]
    ring

theorem total_add (G H : Charge V K) (C : Finset V) (x : Store V K) :
    total (G+H) C x = total G C x + total H C x := by
  simp [total,tally_add,sum_add_distrib]

theorem tree_total (G : Charge V K) (a : h ∈ C) (q : V → ℤ) (τ : Twig V K) :
    total G C (tree h q τ) = tally G C h τ := by
  have g : sons C (fun _ => h) = {h} := by
    ext i
    simp only [mem_sons,mem_singleton]; grind
  have p : part C (fun _ => h) h = C := by ext; simp
  simp [total,tree,g,p]

variable [DecidableEq K]

def whole (t : ℕ) (J : Finset V) : Charge V K :=
  fun C _ f => if J ⊆ C then tax t C f else 0
def touched (t : ℕ) (D : Finset V) : Charge V K := by
  classical
  exact fun C _ f => if (C ∩ D).Nonempty then tax t C f else 0
def proper (t : ℕ) (J D : Finset V) : Charge V K := by
  classical
  exact fun C _ f => if (C ∩ D).Nonempty ∧ ¬J ⊆ C then tax t C f else 0

theorem whole_zero (w : ¬ J ⊆ C) (h : V) (τ : Twig V K) :
    tally (whole t J) C h τ = 0 := by
  apply tally_zero
  intro E z h f
  exact if_neg (fun d => w (Subset.trans d z))

theorem whole_total (w : ¬∃ i, J ⊆ part C x.m i) (x₀ : ℕ) :
    total (whole x₀ J) C x = 0 := by
  exact sum_eq_zero fun i _ => whole_zero (fun y => w ⟨i,y⟩) _ _

theorem nested (d : J ⊆ part C m i) (z : J.Nonempty) (g : J ⊆ part C m j) : i = j := by
  obtain ⟨k,y⟩ := z
  exact (mem_part.mp (d y)).2.symm.trans (mem_part.mp (g y)).2

theorem whole_single (d : J ⊆ part C x.m i) (z : J.Nonempty) (y : i ∈ sons C x.m)
    (t : ℕ) :
    total (whole t J) C x = tally (whole t J) (part C x.m i) i (x.nodes i) := by
  apply sum_eq_single_of_mem i y
  intro j _ n
  exact whole_zero (fun e => n (nested e z d)) _ _


end
end FastLDMI.Armed

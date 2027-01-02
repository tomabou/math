import NR15.Root.WireGrowth

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F}  {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {M₀ : Type} [AddCommGroup M₀] [Module F M₀]
def route (v : ℕ → M₀) (t : Tag F) : M₀ := v t.1 - t.2.2 • v t.2.1

/-- Read through the acyclic wires. Unallocated cells keep their input. -/
def compute (x y : Sheet F) (v : ℕ → M₀) (i : ℕ) : M₀ :=
  if _ : x.free ≤ i ∧ i < y.free ∧ (y.expression i).1 < i ∧ (y.expression i).2.1 < i then
    compute x y v (y.expression i).1 - (y.expression i).2.2 • compute x y v (y.expression i).2.1
  else v i
termination_by i

structure Issued (X D : Finset ℕ) (x : Sheet F) : Prop where
  good : Good X x
  copies : ∀ i ∈ x.named, x.cols (x.link i) = x.cols i
  live : x.live = D
  origin : ∀ i ∈ x.named, x.expression i = Symbol.direct F i

theorem compute_old (h : i < x.free) (v : ℕ → M₀) : compute x y v i = v i := by
  rw [compute,dif_neg (fun u => h.not_ge u.1)]

theorem compute_new (h : x.free ≤ i) (l : i < y.free)
    (s : (y.expression i).1 < i ∧ (y.expression i).2.1 < i) (v : ℕ → M₀) :
    compute x y v i = route (compute x y v) (y.expression i) := by
  rw [compute,dif_pos ⟨h,l,s⟩]
  rfl

variable (g : Issued X D x)
include g

theorem Issued.old (m : i ∈ x.named ∪ D) : i < x.free := by
  rw [← g.live] at m
  exact (mem_union.mp m).elim (g.good.1.early _) (fun u => (g.good.1.separate _ u).2.1)
theorem Issued.away (m : i ∈ D) (e : Grows X x y) : i ∉ y.named := by
  have b := g.good.1.separate _ (g.live.symm ▸ m)
  rw [e.count]; exact fun q => q.elim b.2.2 (fun t => b.2.1.not_ge t.1)
theorem Issued.start (m : i ∈ x.named ∪ D) (v : ℕ → M₀) :
    compute x y v i = v i := compute_old (g.old m) _

theorem Issued.read (m : i ∈ y.named) (e : Grows X x y) (v : ℕ → M₀) :
    compute x y v i = route (compute x y v) (y.expression i) := by
  by_cases q : i ∈ x.named
  · rw [e.ext.tagged _ q,g.origin _ q]
    simp [route,Symbol.direct]
  obtain ⟨a,b⟩ := ((e.count i).mp m).resolve_left q
  exact compute_new a b (e.new _ m q).early _

omit g in
def assigned (x y : Sheet F) (v : ℕ → I → F) (a : I → F) : Columns F :=
  fun i l => if l = 1 then a ⬝ᵥ compute x y v i
    else if i ∈ y.named then y.cols i l else x.cols i l

variable (e : Grows X x y) (v : ℕ → I → F) (a : I → F)
omit g in
theorem assigned_one (t : Tag F) :
    value (assigned x y v a) t = a ⬝ᵥ route (compute x y v) t := by
  simp [value,assigned,route,dotProduct_sub,dotProduct_smul]

include e

theorem Issued.initial (m : i ∈ x.named ∪ D) :
    assigned x y v a i = Function.update (x.cols i) 1 (a ⬝ᵥ v i) := by
  ext l
  by_cases w : l = 1
  · subst l; simp [assigned,g.start m]
  rw [Function.update_of_ne w,assigned,if_neg w]
  rcases mem_union.mp m with u|u
  · rw [if_pos (e.ext.sub u),e.ext.values _ u]
  rw [if_neg (g.away u e)]

theorem Issued.fits : Fits y (assigned x y v a) := by
  intro i m
  rw [assigned_one]
  refine ⟨?_,?_⟩
  · simp only [assigned,ite_true]
    exact congrArg (dotProduct a) (g.read m e v)
  intro l w; simp [assigned,m,w]

end Sheet
end Symbol
end NR15.Root.Flag

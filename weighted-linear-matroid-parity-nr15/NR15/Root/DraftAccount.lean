import NR15.Root.Drafts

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

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable (p₀ : Good X x)

theorem Extends.black (p : Extends x y) (m : i ∈ x.named) : y.black i = x.black i :=
  congrArg Bool.toNat (p.mono _ m)

theorem draft_black (x : Sheet F) (a : Col F) (t : Tag F) :
    (x.draft a t).black x.free = x.black t.1 := by simp [black,draft]

include p₀
theorem Good.draft_account (a : Col F) (t : Tag F) :
    (x.draft a t).account = x.account + 2 * x.black t.1 + x.charged t := by
  let y := x.draft a t
  let unit := fun u : Sheet F => fun i => if (u.expression i).2.2 = 0 then 0 else u.black i
  have e := p₀.1.draft_ext a t
  have v : (∑ i ∈ x.lead, y.black i) = ∑ i ∈ x.lead, x.black i :=
    sum_congr rfl fun i m => e.black (p₀.2.leaders_iff.mp m).1
  have w : (∑ i ∈ x.named, unit y i) = ∑ i ∈ x.named, unit x i := by
    apply sum_congr rfl
    intro i m
    simp only [unit,y,e.black m,e.tagged _ m]
  have z : unit y x.free = x.charged t := by simp [y,unit,charged,black,draft]
  change 2 * (∑ i ∈ y.lead, y.black i) + (∑ i ∈ insert x.free x.named, unit y i) =
    2 * (∑ i ∈ x.lead, x.black i) + (∑ i ∈ x.named, unit x i) + 2 * x.black t.1 + x.charged t
  rw [show y.lead = _ from p₀.1.draft_lead a t,sum_insert p₀.unused,
    sum_insert p₀.1.new,z,v,w,show y.black x.free = _ from draft_black x a t]
  omega

theorem Good.draft_card (a : Col F) (t : Tag F) :
    (x.draft a t).lead.card = x.lead.card + 1 := by
  rw [p₀.1.draft_lead,card_insert_of_notMem p₀.unused]

theorem Good.add (q : a 1 = 0) (h : Present (normal X) a)
    (s : ∀ i ∈ normal X, a i ≠ 0 → x.ink t.1 = x.paint i) :
    Good X (x.draft a t) := by
  let y := x.draft a t
  have p := p₀.1.draft q h s
  exact ⟨p,p₀.extended p (p₀.1.draft_ext a t)⟩

end Sheet
end Symbol
end NR15.Root.Flag

import FastLDMI.Blocking.Pipe.Locus

/-! Rank-two detection on a single suffix. The second operand is
the preferred eliminator, which keeps an ordinary endpoint in at
least one of the children. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}


def Spike (H : Finset I) (x y : I → K) (k : I) :=
  Last H (offer x) (offer y) k ∧ x k ≠ 0 ∧ Signal H (later x y k)

def Flat (H : Finset I) (x y : I → K) :=
  Along H x y ∨ Along H y x

def probe [DecidableEq K] (o : Arms.Dag.Order I) (H : Finset I)
    (x y : I → K) : Option I :=
  match o.last H (offer x) (offer y) with
  | none => none
  | some i =>
    let b := offer (if y i = 0 then y else later y x i)
    if (o.last H b b).isSome then some i else none

omit [Fintype I]

theorem Spike.flip (a : Spike H x y i) (v : y i ≠ 0) :
    Spike H y x i := by
  refine ⟨⟨a.1.1,a.1.2.1.symm,fun _ m n => a.1.2.2 _ m n.symm⟩,v,?_⟩
  obtain ⟨j,m,k⟩ := a.2.2
  refine ⟨j,m,?_⟩
  intro q
  apply k
  have t : x j = (x i / y i) * y j := sub_eq_zero.mp q
  change y j - (y i / x i) * x j = 0
  rw [t,←mul_assoc,div_mul_div_cancel₀ a.2.1,div_self v,one_mul,sub_self]

theorem Spike.distinct (a : Spike H x y i) : ¬Flat H x y := by
  rintro (⟨c,q⟩|b)
  · obtain ⟨j,m,r⟩ := a.2.2
    apply r
    simp [later,q i a.1.1,q j m,mul_div_cancel_right₀ _ a.2.1]
  obtain ⟨c,q⟩ := b
  have v : y i ≠ 0 := fun z => a.2.1 (by rw [q _ a.1.1,z,mul_zero])
  obtain ⟨j,m,r⟩ := (a.flip v).2.2
  apply r
  simp [later,q i a.1.1,q j m,mul_div_cancel_right₀ _ v]

theorem Spike.under (a : Spike H x y i) (v : j ∈ H)
    (n : later x y i j ≠ 0) : j < i := by
  have e : x j ≠ 0 ∨ y j ≠ 0 := by
    by_contra! t;exact n (by simp [later,t])
  exact lt_of_le_of_ne (a.1.2.2 _ v e)
    (fun q => n (by rw [q];simp [later,div_mul_cancel₀ _ a.2.1]))

theorem Spike.tip (a : Spike H x y i) (m : H ⊆ L \ S)
    (k : ∀ i ∈ H, ∀ j ∈ L, i ≤ j → j ∈ H) :
    Tip S L x (later x y i) i := by
  apply last_later (m a.1.1) a.2.1
  exact ⟨(mem_sdiff.mp (m a.1.1)).1,a.1.2.1,fun j v n =>
    le_of_not_gt fun g => g.not_ge (a.1.2.2 _ (k i a.1.1 j v g.le) n)⟩

end
end FastLDMI.Blocking.Route.Pipe

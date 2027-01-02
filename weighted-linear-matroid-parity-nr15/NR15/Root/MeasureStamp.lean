import NR15.Root.MarkedWire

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

structure Measured (K : Matrix I I F) (owner : I → I) (f : I → F)
    (s : Sequence I F) (k : I)
    (y z : Sheet F) (i j : ℕ) (v : ℕ → I → F) (a b : ℕ) (τ : Tip F) : Prop where
  stamp : ∃ p, Stamp K owner f s k p y z i j v a b ∧ p.val = τ.1 ∧
    (Clear y z j (y.link i) → Contribution K owner f s k p (v (y.link i)) τ.2 ∧
      (τ.2 ≠ 0 → y.link i ∈ z.lead ∧ y.ink (y.link i) = y.ink j))


variable (s₀ : Slot K owner f ρ heavy R V X D v η x J y L i j z₀ M J₂ w H k₀)
    (e₀ : Marker X D x y z₀ i j L M τ)
local notation "W" => assemble x w v η L i M H
include s₀

include e₀
theorem measure_stamp : Measured K owner f W k₀ y z₀ i j v L.length M.length τ := by
  obtain ⟨P,t,Q,e,u,z,c,l⟩ := e₀.witness
  obtain ⟨p,o⟩ := s₀.stamp
  have d : τ.1 < (W).length := by
    simp [assemble,Sheet.sequence,u,e]; omega
  let r : Fin (W).length := ⟨_,d⟩
  have w' : r = p := by
    by_contra b
    exact one_ne_zero ((raw_stamp s₀ e r u z).symm.trans (o.single r b))
  have d' : p.val = τ.1 := by rw [← w']
  refine ⟨p,o,d',fun h => ?_⟩
  obtain ⟨m,v',b⟩ := o.result h
  have a := raw_correction (τ:=τ) s₀ p e (d'.trans u) (c h)
  have eq : m = τ.2 := by
    by_cases y' : m = 0 ∧ τ.2 = 0
    · exact y'.1.trans y'.2.symm
    have nz : v (y.link i) ≠ 0 := live_axis s₀ <|
      if t : m = 0 then l h (fun u => y' ⟨t,u⟩) else (b t).1
    exact smul_left_injective F nz (add_left_cancel (v'.row.symm.trans a))
  rw [← eq]
  exact ⟨v',b⟩

end NR15.Root.Loom

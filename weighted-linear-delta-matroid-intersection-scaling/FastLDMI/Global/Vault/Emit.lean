import FastLDMI.Global.Vault.Deposit

/-! # Actual pulse cost and observations of an insertion -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Vault
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}


structure Licensed (c₀ : Settings V W) (ω : Axis W) (solver : Solver K) : Prop where
  capacity : c₀.v.len ≤ ω.len
  deposit : Stock c₀.γ c₀.d
  menu : Press.CoversAll c₀.bands V
  solve : Works c₀.v.len c₀.γ solver

def Emitted (c₀ : Settings V W) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (A : Node V K) (z : Stage W K × Register V W K) :=
  (∃ gift, board z.2 A = some (Slate.save gift) ∧ z.1 = gift.up) ∧
    In c₀ R₀ F₀ A z.2 (z.1.image F₀)

variable {solver : Solver K}

theorem emit (s : Licensed c₀ ω solver)
    (t : Alt P.mat) (o : Honest P) (g : EvenLegal P)
    (z : Valid P (fork C h q l φ x a) M)
    (f : Prepared c₀.v c₀.γ c₀.d C h x φ l p)
    (y : Loose c₀ R₀ F₀ (fork C h q l φ x a)) :
    (Slate.emitter c₀.v ω solver (Slate.packet c₀.d P F₀ p) R₀).Ensures
      (Emitted c₀ R₀ F₀ (fork C h q l φ x a))
      (Slate.price ω.len c₀.γ (depth (fork C h q l φ x a)-1) C.card
        (C.card - (part C x.m p.child).card)) := by
  have r : Live P (fork C h q l φ x a) := ⟨_,z⟩
  unfold Valid fork at z
  dsimp only at z
  cases z with
  | fork br c =>
    obtain ⟨b,w⟩ := y
    obtain ⟨X,b₁,u⟩ := assembled_all (fun _ => source br.low) w
    have d₁ : Badge.Ready P (inside C) x _ X :=
      children br.low fun _ v => (u _ v).solved (child_real c v) t o
    have d₂ : Reads c₀.γ (depth (fork C h q l φ x a)-1) C x.m X R₀ := by
      intro i p
      exact (u _ p).fits (Nat.le_sub_one_of_lt (depth_child p))
    have h₀ : 0 < depth (fork C h q l φ x a) :=
      Nat.zero_lt_of_lt (depth_child f.best.1)
    apply (emitter_ok f br s.deposit s.menu s.capacity t o g d₁ d₂ b₁ s.solve).post
    rintro _ ⟨Y,gift,u₀,rfl⟩
    rw [Nat.sub_add_cancel h₀] at u₀
    exact ⟨⟨gift,Slate.same ..,rfl⟩,deposit s.deposit r f b b₁ u u₀⟩

end
end FastLDMI.Global.Vault

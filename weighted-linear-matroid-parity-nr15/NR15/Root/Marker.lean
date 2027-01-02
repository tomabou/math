import NR15.Root.TipFind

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

structure Marker (X D : Finset ℕ) (x y z : Sheet F) (i j : ℕ) (L M : Log F)
    (r : Tip F) : Prop where
  witness : ∃ P t Q, M = P ++ t :: Q ∧ r.1 = L.length + P.length ∧
    (∀ θ : ℕ → F, Listens y z θ → Signal x D j θ →
      Stops θ P ∧ route θ t.1 = θ j ∧ Stops θ Q) ∧
    (Clear y z j (y.link i) → ∀ θ : ℕ → F, Listens y z θ →
        route θ t.1 = θ j + r.2 * θ (y.link i)) ∧
    (Clear y z j (y.link i) → r.2 ≠ 0 → y.link i ∈ z.lead)


variable (a₀ : Event X D x J y L i j z₀ M)
include a₀

theorem marker (q : ∀ i ∈ z₀.named, nodes B i = z₀.expression i)
    (p : Focus (sheet B) L.length M)
    (d : Index.entry X y z₀ i j L.length M.length v₀) :
    Marker X D x y z₀ i j L M (measure B v₀ j) := by
  obtain ⟨P,t,Q,l,m,c⟩ := local_mark a₀
  obtain ⟨_,b,w⟩ := m _ (tip_reads a₀ j) (tip_signal a₀)
  rw [tip_first a₀] at b
  have eq : measure B v₀ j =
      (L.length+P.length,route (trigger y z₀ (y.link i)) t.1) := by
    simp only [measure,d.1,(d.2 a₀.hub).1,Nat.add_sub_cancel_left,
      strike_eq a₀.prior.done (tip_grows a₀) q]
    rw [l] at p ⊢
    exact locate_one p (b.trans_ne one_ne_zero) w
  rw [eq]
  refine ⟨P,t,Q,l,rfl,m,?_,?_⟩
  · intro e θ u
    obtain ⟨r,a,_⟩ := c e
    rw [a _ u,a _ (tip_reads a₀ _),(tip_second a₀).1,(tip_second a₀).2]
    ring
  intro e d
  obtain ⟨r,a,v⟩ := c e
  apply (v ?_).2.1
  intro h
  apply d
  rw [a _ (tip_reads a₀ _),(tip_second a₀).1,(tip_second a₀).2,h]
  ring

theorem entry_mark (d : Index.entry X y z₀ i j L.length M.length v₀) :
    v₀.2.1 = y.link i ∧ v₀.2.2 = odd X y z₀ i j := by
  obtain ⟨q,e,t⟩ := d.2 a₀.hub
  refine ⟨q,?_⟩
  rcases a₀.arm.arm with h|h
  · exact e (a₀.prior.ext.sub (a₀.soon h).2.1)
  exact (t (a₀.prior.absent a₀.arm.prev h).1.2).trans (a₀.dedicated h).2.symm

end NR15.Root.Loom

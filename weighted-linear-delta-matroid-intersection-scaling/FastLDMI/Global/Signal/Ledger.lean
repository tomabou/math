import FastLDMI.Global.Signal.Advance

/-! # Subchain stock bounded by total real side payments -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder Badge
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)} {o : W ≃ U} {s : Slots U}
    {D : Finset V} {J : Finset U} {E : Finset W}

open Finder.Pressure Finder.Shadow Delivery Finder.Inventory
variable {income β γ : ℕ} {Z : Wave W} {τ : Test W} {d : U → W} {raw : W → V}
    {m : Heavy.Machine U K} {p : U} {v : V} {y : U}


def Paid (l : Delivery.Pack W K) (a b : Wave W) (n : ℕ) :=
  ∃ x : List (Test W × ℕ), l.map Stage.test = x.map Prod.fst ∧
    Follows Prod.fst Prod.snd a x b ∧ weighted Prod.snd x ≤ n

variable {a b c : Wave W} {l r : Delivery.Pack W K} {m n : ℕ} {t : Stage W K}

theorem Paid.empty (a : Wave W) (m : ℕ) : Paid ([] : Delivery.Pack W K) a a m :=
  ⟨[],rfl,.nil _,Nat.zero_le _⟩

theorem Paid.single (e : Ticket a t.test n b) : Paid [t] a b n :=
  ⟨[(t.test,n)],rfl,.cons e (.nil _),by simp [weighted]⟩

theorem Paid.join (u : Paid l a b m) (v : Paid r b c n) :
    Paid (l++r) a c (m+n) := by
  obtain ⟨x,p,q,z⟩ := u
  obtain ⟨y,s,w,h⟩ := v
  exact ⟨x++y,by rw [List.map_append,List.map_append,p,s],q.join w,by
    simp only [weighted,List.map_append,List.sum_append];exact Nat.add_le_add z h⟩

theorem Paid.mono (u : Paid l a b m) (e : m ≤ n) : Paid l a b n := by
  obtain ⟨x,p,q,z⟩ := u; exact ⟨_,p,q,z.trans e⟩

theorem Paid.fund [DecidableEq K] (u : Paid l a b m) (S : Finset ℕ) (M A : ℕ) :
    stock S M A l ≤ S.card*(M^3*(12*m)) := by
  obtain ⟨x,p,q,z⟩ := u
  exact (Tape.funded q p).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ z)))

end
end FastLDMI.Global.Signal

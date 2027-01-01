import FastLDMI.Arms.TJ.Loom.Rows

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

namespace Links

theorem unique (z : Links h B s D m c v tgt l N P) : UniqueEntries (flat N) := by
  induction z with
  | nil => simp [UniqueEntries,flat]
  | @cons l N P X o b G pos a _ _ _ ih =>
    intro e u
    change e ∈ ⟨o.pivot,o.api⟩::flat N at u
    rcases List.mem_cons.mp u with rfl|t
    · exact a.unique
    exact ih _ t

variable {G : TF.Book V K J.length}

theorem joined_time (z : Links h B A.zone D m c v tgt 0 N P)
    (u : TF.Complete h B A v tgt P C T J G) (r : V → K) :
    (applyAll (flat N) J r).time ≤ (c+150000000)*(J.length+1) := by
  have e := (u.printed.eval (fill n (flat N) r).result).2.trans
    (Nat.mul_le_mul_left 180 u.volume)
  have a := z.fill_bound r
  have y := a.trans (show (c+50)*n+15 ≤ (c+50)*(J.length+1)+15 by rw [← u.tally])
  rw [← u.rule.dim] at e
  simp only [applyAll,steps,List.length_cons,List.length_nil]
  ring_nf at e y ⊢
  omega

theorem joined [DecidableEq K] (z : Links h B A.zone D m c v tgt 0 N P)
    (u : TF.Complete h B A v tgt P C T J G) (o : Order (Fin n)) :
    Coat.Partial (erased D m A.zone) (TF.joined (flat N) o C J) G (c+150000000) := by
  obtain ⟨U,b,w⟩ := z.reference
  refine ⟨⟨?_,z.joined_time u⟩,rfl,?_,?_⟩
  · intro r a
    simp only [TF.joined,applyAll,z.fill_row u.slice.march a]
    exact (u.eval r).1
  · intro i
    obtain ⟨q,t,v⟩ := b.found u o i
    exact ⟨q,t,w.symm.retrieve v⟩
  intro i q t v
  exact b.fetch_spec u (w.retrieve v)

end Links

end Loom

end
end FastLDMI.Arms.TJ

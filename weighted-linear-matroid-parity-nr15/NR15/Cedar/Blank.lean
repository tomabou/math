import NR15.Cedar.Local

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {h : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}
variable {a₀ a₁ : Entry F} {q q' : List (Entry F)}
open NR15.Vote


theorem rank_of_wins [NeZero n] (g : ∀ k < x.count, Wins x n k)
    (b : ∀ k < x.count, ∃ i : Fin n, (x.flags k).1 = i.val) : Rated x n := by
  refine ⟨⟨fun _ _ => order_inj ..,fun _ h _ _ => order_eq h,
    fun _ h _ _ => order_ne h,?_⟩,g,?_⟩
  · intro k h j q i s t u
    have h₀ := g k h j q i s t u
    refine ⟨h₀.1,fun e => ⟨(h₀.2 e).1,fun l => (h₀.2 e).2 ⟨(h₀.2 e).1,fun v => (l v).elim⟩⟩⟩
  intro k h
  obtain ⟨i,t⟩ := b _ h
  change (x.tape.2.1.2 k).1 = i.val at t
  change (x.tape.2.1.2 k).1 = _
  simp only [Old.pin,t,dite_eq_left i.isLt]

theorem empty {z : Depot F} (h : (initialArchive z).1 = 0) : Canonical z := by
  intro n e _
  let x := replica n (leafPrice n (Branched.start z 0)) (initialArchive z)
  have c : x.count = 0 := h
  refine ⟨x,rfl,fun i => ?_,rank_of_wins (fun _ u => by omega) (fun _ u => by omega),fun k h => by omega⟩
  change (if g : i.val < n then _ else (0:ℤ)) = _
  rw [dite_eq_left i.isLt]

theorem blank {z : Depot F} (h : ∀ i < z.1.1.1.1.1, (z.2 i).2.1 = 0) :
    Canonical z := by
  apply empty
  have d : pending (unroll z) = false := by
    by_contra! e
    obtain ⟨i,o,_⟩ := priority (n:=z.1.1.1.1.1) (z:=unroll z) rfl (Bool.eq_true_of_not_eq_false e)
    have y := ((group_iff (z:=unroll z) rfl).mp o).1
    exact (Nat.lt_irrefl 0) ((of_decide_eq_true y).trans_eq (h _ i.isLt))
  rw [initialArchive,Collect.extract,Collect.result,Collect.done d]
  rfl


end NR15.Cedar

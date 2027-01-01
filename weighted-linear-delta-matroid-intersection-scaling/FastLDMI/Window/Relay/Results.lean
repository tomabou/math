import FastLDMI.Window.Relay.Seal

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Relay
variable {b : V → Bool} {v : Index V} {r₀ : Option V → ℕ}
variable {J : Dates V} {e₁ : Bank V K}

theorem certify_ok (v : Index V) {X : Sheet V K} (a : e.Serves E κ)
    (b : Function.Injective g) (t : X.desk.Plays D s R p) (m : ℕ) (z : s.Closed M) :
    let k := certify v X D.hub g m e
    Results D E s g m X.entries k.value.1 k.value.2 ∧
    k.cost ≤ unit κ*(Fintype.card V+1)*((added s).card+1) := by
  obtain ⟨j,h⟩ := catalog_ok v t z g m
  obtain ⟨i,f⟩ := j.makeTrace_ok v a b t z
  obtain ⟨r,q⟩ := j.register_ok v a b t X.entries
  refine ⟨⟨i,r⟩,?_⟩
  simp only [certify,steps,List.length_cons,List.length_nil]
  let n := Fintype.card V
  let u := (added s).card
  have l := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h f) q) 33
  refine le_trans l ?_
  unfold unit
  apply Nat.le_of_sub_eq_zero
  simp only [mul_add,add_mul,mul_one,one_mul]
  rw [Nat.sub_eq_zero_iff_le]
  generalize Fintype.card V = i
  generalize (added s).card = j
  ring_nf
  omega

theorem Interval.arms (p : Interval D s g h b₀) (v : s.Valid M)
    (k : 0 < s.stamp h) (x : s.mode h = .pin) :
    Gold s.rank b₀.cut (oldTests s D) ((family D.hub h).erase h) g b₀.hit := by
  apply gold_iff.mpr
  refine (gold_iff.mp p.best).congr ?_
  rintro ⟨j,b⟩
  simp only [inZone,mem_erase]
  refine ⟨fun a => ⟨⟨?_,a.1⟩,a.2⟩,fun a => ⟨a.1.2,a.2⟩⟩
  intro e
  subst j
  exact a.2.2 (pin_clear v k x a.2.1.1)

end Relay

end
end FastLDMI.Gliding

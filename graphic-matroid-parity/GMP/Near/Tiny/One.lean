import GMP.Near.Tiny.Transfer

/-!
# Constant amortized work per small-list request
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Reduction.ArrayCode

variable {E : Type}

def Responds (k : ℕ) (rev : Bool) (b : Bins.Access E) (C F : ℕ) :=
  ∀ S v P w, Legal k rev b S v P →
    owner v < (place v).lib.1.size → Valid (place v).d (place v).lib S w →
    let r := runOne k rev b (v,w)
    Valid (place v).d (place v).lib S r.1.1 ∧
    Union.Result ((place v).wanted P S (ref v)) r.1.2 ∧
    r.2+bank (place v).d (place v).lib C r.1.1 ≤ bank (place v).d (place v).lib C w+F

private theorem extra {x c t s p b : ℕ}
    (run : x+c*t ≤ c*(s+2)) (price : p ≤ b) :
    x+p+5+c*t ≤ c*s+(c*2+b+5) := by
  rw [Nat.mul_add] at run
  omega

theorem one_spec (k : ℕ) (rev : Bool) (b : Bins.Access E) :
    ∃ C F, Responds k rev b C F := by
  obtain ⟨C,run⟩ := loop_spec b
  obtain ⟨B,cost⟩ := (pageFormula k rev E).bounded
  refine ⟨C,C*2+B+5,?_⟩
  intro S v P w legal hu valid
  let z := simulate k rev b v w
  have before : (place v).Local S (load w (owner v)) := valid.hold _ hu
  have ok : done (place v) S (ref v) P z.1 ∧
      z.2 + C*(place v).debt z.1.1 ≤ C*((place v).debt (load w (owner v))+2) :=
    run k rev S v P _ legal before
  have charge := extra ok.2 (cost v)
  have state : Valid (place v).d (place v).lib S (Cost.write w (owner v) z.1.1).1 :=
    valid.store hu ok.1.1
  have bill := valid.charge (s := z.1.1) hu charge
  dsimp only
  rw [one_eq]
  exact ⟨state,ok.1.2,bill⟩

end GMP.Near.Tiny

import FastLDMI.TS2.Strip.Seed

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}

open Dag Coordinates
variable [Fintype I] [DecidableEq I] [DecidableEq K]
variable {p : Rig I V} {P : List (Site V K)} {R : Bank I V K} {l m o : ℕ}

theorem spend (p : Rig I V) (K : Type) [Field K] {a f : ℕ}
    (r : 2 < a) (b : a ≤ p.n) (y : m ≤ 7*DNS.rate p.l*a^2+10)
    (v : p.T*o ≤ p.unit K*(l+1)*a + p.T*(16*a+3)) (w : p.T*f ≤ p.bill K*a) :
    p.T*(inspect+m+o+f) ≤ p.unit K*(l+1+1)*a := by
  have j : inspect+m+(16*a+3) ≤ (200+48*p.k+7*DNS.rate p.l*p.n)*a := by
    rw [show inspect = 20 from rfl]
    nlinarith [Nat.mul_le_mul_left (7*DNS.rate p.l) (Nat.mul_le_mul_right a b)]
  have c := Nat.mul_le_mul_left p.T j
  have e : p.unit K*(l+1+1)*a = p.unit K*(l+1)*a +
      (p.bill K+p.T*(200+48*p.k+7*DNS.rate p.l*p.n))*a := by
    change _ = p.unit K*(l+1)*a+p.unit K*a
    ring
  rw [e]
  nlinarith

theorem large_seed (g : p.Good) (w : ∀ q, Whole h (U q)) (c : Clean h B s)
    (a : 2 < s.card)
    (ih : ∀ P, Slice h B s P → ∀ X ∈ P, Seed p h B U l X.zone) :
    Seed p h B U (l+1) s := by
  have b := (card_le_univ s).trans (dimension p.α).le
  obtain ⟨P,m,r,z,f⟩ := DNS.fresh p.u c (b.trans g.size)
  obtain ⟨L,t,y,j,v⟩ := stem_seed z.march (ih _ z)
  have k := j.length
  have d : L.length ≤ p.n := by omega
  have e : L ≠ [] := by
    intro t
    rw [t] at j
    rw [j.last,card_empty] at a
    omega
  exact ⟨_,_,.branch a r y,
    blocks_val g.engine p.d p.u p.α p.δ g.pos w j c d,
    spend p K a b f v (blocks_time g.engine p.d p.u p.α p.δ g.pos g.cover w j c e d)⟩

theorem seed_exists (g : p.Good) (w : ∀ q, Whole h (U q)) (c : Clean h B s)
    (a : s.Nonempty) (b : s.card ≤ 2^l) : Seed p h B U l s := by
  induction l generalizing s with
  | zero =>
    rw [pow_zero] at b
    have o := card_pos.mpr a
    have e := c.whole.even c.binary
    omega
  | succ l ih =>
    by_cases j : 2 < s.card
    · refine large_seed g w c j ?_
      intro P z X h
      obtain ⟨v,f,_⟩ := z.march.member h
      have d := z.small j h
      rw [pow_succ] at b
      exact ih (c.restrict f v.whole) ⟨_,v.mem⟩ (by omega)
    have o := card_pos.mpr a
    have e := c.whole.even c.binary
    exact small_seed p w c (by omega) _

end Strip

end
end FastLDMI.TS2

import FastLDMI.Shade.Weight

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}
open Unroll
variable {s v w : List (Stamp V K)} {c : Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}
open Armed
variable {G : Charge V K}

variable [DecidableEq K]

theorem by_cover {a k q c : ℕ} (p : 0 < k)
    (b : threshold a k * q ≤ (40+10*c)*a*k) : q ≤ (40+10*c)*k^3 := by
  have g := threshold_cover a p
  have h : 0 < threshold a k := Nat.succ_pos _
  apply Nat.le_of_mul_le_mul_left _ h
  exact b.trans ((Nat.mul_le_mul_right k (Nat.mul_le_mul_left (40+10*c) g)).trans
    (le_of_eq (by ring)))

structure Economy (D : Finset V) (φ : Finset V → Bool) (a c : ℕ)
    (r : List (Event V K)) : Prop where
  small : light D φ (threshold a D.card) r ≤ (40+19*c)*a*D.card
  large : r.countP (heavy D (threshold a D.card)) ≤ (40+10*c)*D.card^3

theorem economical {c : ℕ} (w : Given n c P Q C D h x L)
    (s : Solved n P Q C h x.q L (x.nodes h) z M)
    (b : History n (c*D.card) P Q D C h x.q L (x.nodes h) z M)
    (u : Run P C x L r) (v : Run Q C z.out M r') (k : D.card ^ 2 ≤ C.card) :
    Economy D (mask D r c) C.card c r ∧ Economy D (mask D r c) C.card c r' := by
  let t := threshold C.card D.card
  let φ := mask D r c
  have m := mass w s b u v k
  have e := quiet_cost w s b u v
  have d : light D φ t r + light D φ t r' ≤ (40+19*c)*C.card*D.card := by
    apply le_trans (Nat.add_le_add (light_le ..) (light_le ..))
    unfold φ t
    rw [add_add_add_comm]
    exact (Nat.add_le_add m e).trans (le_of_eq (by ring))
  have h : r.countP (heavy D t) + r'.countP (heavy D t) ≤ (40+10*c)*D.card^3 := by
    apply by_cover (a:=C.card) (card_pos.mpr w.nonempty)
    rw [mul_add]
    exact (Nat.add_le_add (heavy_le ..) (heavy_le ..)).trans m
  exact ⟨⟨(Nat.le_add_right ..).trans d,(Nat.le_add_right ..).trans h⟩,
    ⟨(Nat.le_add_left ..).trans d,(Nat.le_add_left ..).trans h⟩⟩


end
end FastLDMI.Shade

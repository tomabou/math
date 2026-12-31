import Rank2.Internal.ResidualSpeed

/-! A single nonrecursive routine handles every prime restriction as
well as the universal-vertex outcome of numerical exposure. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Polynomial
open Rank2.Prime (Edge edge_induct)

variable {K : Type} [Field K] {m d h w L : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {q : PrimeSolver d m}
    {P Q : ℕ[X]} {E : Star.Kit d m L} {F : Star.Fee} {ε : ℝ}

structure Principal (a : Left m K) (C : Mid m K) (b : Right m K) : Prop where
  pairwise : Local a C b (Support.all m)
  active : Active a b (Support.all m)
  atomic : Atomic (system pairwise active) Set.univ
  linked : Linked (system pairwise active) Set.univ
  primary : NoCenter (Rect.normal a C b) → Naji.Prime (Edge (Rect.normal a C b))

def PrincipalCorrect (q : Atom d m) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (a : Left m K) (C : Mid m K) (b : Right m K), Stage.Alphabet g h z → 2 ≤ h →
    Small g h a → Small g h C → Small g h b → Principal a C b →
    Yields g q (z,a,C,b) (RightAnswer true a C b) w (P.eval (h+d+m))

def PrincipalSpeed (s : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d m : ℕ, 5 ≤ m → c*width m ^ 2 ≤ d → ∃ (q : Atom d m) (w : ℕ),
      PrincipalCorrect q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s

namespace Principal
open Docket

theorem atomic_of_prime {V A : Type} [Monoid A] {G : Web V A}
    (hp : Naji.Prime G.edge) : Atomic G Set.univ := by
  intro S _ h
  rw [show Set.univ \ S = Sᶜ by ext; simp] at h ⊢
  exact hp.simple S (fun i hi j hj he x hx y hy => (h i hi j hj he x hx y hy).edges he)

theorem linked_of_prime {V A : Type} [Monoid A] {G : Web V A}
    (hp : Naji.Prime G.edge) : Linked G Set.univ := by
  intro S _ hs ht
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,-,hj⟩ := ht
  by_contra hn
  exact hj (edge_induct hp (u := fun x => x ∈ S) (fun x y e h =>
    by_contra fun h' => hn ⟨x,h,y,⟨trivial,h'⟩,e⟩) hi j)

theorem of_prime (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hp : Naji.Prime (Edge (Rect.normal a C b))) : Principal a C b :=
  ⟨hl,ha,atomic_of_prime hp,linked_of_prime hp,fun _ => hp⟩

theorem of_center (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hp : Atomic (system hl ha) Set.univ) (hc : Linked (system hl ha) Set.univ)
    (hh : ∃ k, Whole (Rect.normal a C b) k) : Principal a C b :=
  ⟨hl,ha,hp,hc,fun he => False.elim (he hh.choose hh.choose_spec)⟩

def part (hd : 6 ≤ d) (q : PrimeSolver d m) : RawSolver d m :=
  .seq (openF d m) (prime true hd q)
def partW (m w : ℕ) := Prepared.prepW m + primeW m w
def partH (m d h : ℕ) (P : ℕ[X]) := max h (primeH m d h P)

theorem reduce (he : E.Valid F) (hL : 0 < L) (o : Fin m) (hd : 6 ≤ d)
    (hq : PrimeCorrect true q w P)
    (hh : ∀ h, partH m d h P ≤ Q.eval (h+d+m)) {J : ℕ[X]}
    (hj : ∀ h, fullH m L h d F Q ≤ J.eval (h+d+m)) :
    PrincipalCorrect (Cut.reduce true E hL o hd (part hd q))
      (fullW true m L (partW m w) F) J := by
  intro K _ _ g h z a C b hz h₂ ha hc hb hp
  have ht := prepareRaw_ok hz ha hc hb
  have hi : Admissible g (cellsH h) z a C b :=
    ⟨h₂.trans (le_max_left ..),ht.low,hz.1,hp.pairwise,hp.active,hp.atomic,hp.linked⟩
  let H := fullH m L h d F Q
  have h₀ : cellsH h ≤ H := le_max_left ..
  have h₁ : centerH m L (cellsH h) F ≤ H := (le_max_left ..).trans (le_max_right ..)
  have h₂ : partH m d (cellsH h) P ≤ H :=
    (hh _).trans ((le_max_right ..).trans (le_max_right ..))
  have hf := Yields.seek (R := RightAnswer true a C b)
    (q := atCenter true E hL o hd) (r := part hd q)
    (w' := partW m w+centerW true m L F)
    (fun i => (hi.whole_ok i).weaken le_rfl h₀)
    (fun i h => (hi.center_ok true he hL o hd h).weaken (Nat.le_add_left ..) h₁)
    (fun h => (Yields.seq (open_ok hi.low hi.bound)
      (prime_ok hi hd (hp.primary h) h hq)).weaken (Nat.le_add_right ..) h₂)
  rw [Fintype.card_fin] at hf
  exact (Yields.seq ht hf).weaken le_rfl ((max_le h₀ le_rfl).trans (hj h))


theorem bits (P : ℕ[X]) : ∃ Q : ℕ[X], ∀ h d m, partH m d h P ≤ Q.eval (h+d+m) := by
  let L := fun x : ℕ × ℕ × ℕ => x.1+x.2.1+x.2.2
  have ph : Poly L (fun x => x.1) := Poly.basic (fun _ => by unfold L; omega)
  have pd : Poly L (fun x => x.2.1) := Poly.basic (fun _ => by unfold L; omega)
  have pm : Poly L (fun x => x.2.2) := Poly.basic (fun _ => by unfold L; omega)
  obtain ⟨Q,hQ⟩ := ph.envelope (poly_prime P ph pd pm)
  exact ⟨Q,fun h d m => hQ (h,d,m)⟩

theorem speed (hε : 0 < ε) (hp : PrimeSpeed true (5/2+ε)) :
    PrincipalSpeed (5/2+ε) := by
  obtain ⟨c,R,hR⟩ := Star.available hε
  obtain ⟨b,D,P,hD,hq⟩ := hp
  obtain ⟨Q,hQ⟩ := bits P
  obtain ⟨J,hJ⟩ := Star.total_bits R Q
  let A := {a : ℕ × ℕ // (a.2:ℝ) ≤ D*(width a.1:ℝ)^(5/2+ε)}
  let m := fun a : A => a.val.1
  have hw : Growth m (5/2+ε) (fun a => a.val.2) := ⟨D,hD,fun a => a.property⟩
  have ht : Growth m (5/2+ε) (fun a => partW (m a) a.val.2) :=
    ((prep_growth m).lift (by linarith)).add (hw.add ((answer_growth m).lift (by linarith)))
  obtain ⟨B,hB,hb⟩ := ht
  obtain ⟨E,hE,he⟩ := budget_center true R hε hB
  refine ⟨c+b,E,J,hE,?_⟩
  intro d m hm hd
  rw [Nat.add_mul] at hd
  have ht : width m ≤ width m ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (by unfold width; omega)
  have hr := Nat.mul_le_mul_left c ht
  obtain ⟨F,t,hF,ht'⟩ := hR d m (by omega)
  obtain ⟨q,w,hq',hw⟩ := hq d m hm (by omega)
  exact ⟨_,_,reduce hF (Bridge.frames_pos m) ⟨0,by omega⟩ hF.grid hq' (Q := Q)
    (fun h => hQ h d m) (fun h => hJ m h d t),he ⟨m,t,partW m w,ht',hb ⟨(m,w),hw⟩⟩⟩

end Principal
end Rank2.Internal.Cut

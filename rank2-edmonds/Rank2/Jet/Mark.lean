import Rank2.Internal.HitTiming
import Rank2.Catch.Find

/-! On demand compute one entry of the vector used by the collision
lemma. This permits the walk search to avoid tabulating a dense vector. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

namespace Sweep
open Finset
open scoped Classical
variable {σ : Equiv.Perm (Line m)} {u₀ : Cover m}

open Internal Code Large Large.Flow
variable {θ : Line m → Bool} {b₁ b₂ b₃ t₁ t₂ t₃ : ℕ} {W : Wire}

variable [DecidableEq K] {u₀' : Dom S → K} 

variable {N t : ℕ} {δ : Fin 2}

variable {φ : Line m → Bool} {z₁ z₂ : Peak} {c₀ : Peak × Peak}



def maskEntry (p q : ℕ) (c : Peak × Peak) : Code Scalar Scalar :=
  .cond (onTime p q c) .arg (.lit false)

theorem mask_ok (hs : BothSeen B x y a b e.1 N c₀) (hp : p < N) (hq : q < N)
    (hv : height g (entry B x a e.1 e.2 c₀.1) ≤ h) (hh : 2 ≤ h) :
    Cost g (maskEntry p q c₀) (entry B x a e.1 e.2 c₀.1) (mark B x y a b p q e) 20 h := by
  have he : (atOrder p c₀.1 && atOrder q c₀.2) = true ↔ Border B x y a b p q e.1 := by
    rw [Bool.and_eq_true,correctOrder hs.left hp,correctOrder hs.right hq]
    rfl
  unfold maskEntry mark
  refine (Cost.cond (p:=.arg) (q:=.lit false) (w':=1) (h':=h)
    (onTime_ok g (W:=Scalar) (entry B x a e.1 e.2 c₀.1) p q c₀) ?_).weaken
      le_rfl (Nat.zero_max _).le
  by_cases hi : (atOrder p c₀.1 && atOrder q c₀.2) = true
  · rw [ite_eq_left hi,ite_eq_left (he.mp hi),←correct_entry ((correctOrder hs.left hp).mpr (he.mp hi).1)]
    exact ⟨⟨rfl,Nat.zero_le _,Nat.zero_le _⟩,hv⟩
  rw [ite_eq_right hi,ite_eq_right (mt he.mpr hi)]
  exact (Cost.lit _ _ false).weaken le_rfl hh

def readMark (S U : Area m) (θ φ : T → Bool) (N p q : ℕ) (e : T) : Code (Duo m) Scalar :=
  ((twin S U θ φ N e).post (maskEntry p q)).finish

theorem readMark_ok (ha : Ready g h B x u) (hb : Ready g h B y u)
    (hx : Within S x) (hy : Within U y) (θ φ : T → Bool)
    (hp : p < N) (hq : q < N)
    (hk : 2*(S.card+1) ≤ k) (hk' : 2*(U.card+1) ≤ k) (e : T) :
    Cost g (readMark S U θ φ N p q e) (duo B x y u)
      (mark B x y (Lens.chooseRow θ u) (Lens.chooseRow φ u) p q e)
      (2*fee k N+20) (guardH k N h) := by
  obtain ⟨c,hs,hu,ht⟩ := twin_ok ha hb hx hy θ φ N e hk hk'
  have hm := mask_ok (e:=e) hs hp hq hu (by unfold guardH;omega)
  exact ⟨(ht.post (f:=maskEntry p q) hm.run).finish.weaken le_rfl (by omega),hm.low⟩

abbrev Board (m : ℕ) := Both (Flat.Weights m) (Duo m)

def detect (S U : Area m) (θ φ : T → Bool) (N p q : ℕ) (u : Cover m) (e : T) :
    Flow (Board m) (Board m) T :=
  Chase.detect .fst (fun r => .seq .snd (readMark S U θ φ N p q r)) u e

theorem detect_ok (hl : l.Sound g h) (ha : Ready g h B x u) (hb : Ready g h B y u)
    (hx : Within S x) (hy : Within U y) (θ φ : T → Bool)
    (hp : p < N) (hq : q < N)
    (hk : 2*(S.card+1) ≤ k) (hk' : 2*(U.card+1) ≤ k) (he : e ∉ l.flat.live)
    (hv : mark B x y (Lens.chooseRow θ u) (Lens.chooseRow φ u) p q e ≠ 0) :
    ∃ r o, l.recs r = some o ∧
      ¬ (o.ends.eqn (l.raw r)).Holds
        (mark B x y (Lens.chooseRow θ u) (Lens.chooseRow φ u) p q) ∧
      Holds (detect S U θ φ N p q l.page e) (height g)
        (l.raw,duo B x y u) (l.raw,duo B x y u) r
        (Chase.seekW m (2*fee k N+20)) (Chase.testH m (guardH k N h)) := by
  have h₁ : h ≤ guardH k N h := by unfold guardH;omega
  have h₂ : Cost g (.fst : Code (Board m) (Flat.Weights m)) (l.raw,duo B x y u)
      l.raw 0 (guardH k N h) :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,fun i => (hl.low i).trans h₁⟩
  refine Chase.detect_ok (val:=fun r => .seq .snd (readMark S U θ φ N p q r)) hl h₂ ?_ he hv
  intro r
  have hv' := readMark_ok ha hb hx hy θ φ hp hq hk hk' r
  have hf : Meets ((.snd : Code (Board m) (Duo m)).run (height g)
      (l.raw,duo B x y u)) (duo B x y u) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨(seq_meets hf hv'.run).weaken (Nat.zero_add _).le (by omega),hv'.low⟩

end Sweep
end Rank2.Local

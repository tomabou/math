import Rank2.Forest.Flow
import Rank2.Large.Flow

/-! Real amortized costs as continuations. Every accepted use of a
fragment still produces an actual run and an integer bound on that
run. Prices may depend on the observed result of a branch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Forest Run
variable {A B C W : Wire} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {I J : Type*} {V : I → Wire} {U : J → Wire}
    {x : A K} {y : B K} {z : C K}
    {p : Flow A V} {q : Flow B U} {P P' : ∀ i, V i K → ℝ → Prop}
    {Q : ∀ j, U j K → ℝ → Prop} {w b h t : ℕ} {r s : ℝ}

def Under (g : Gauge K) (q : Code A B) (x : A K) (R : B K → Prop) (r : ℝ) (h : ℕ) :=
  ∃ w : ℕ, (w:ℝ) ≤ r ∧ Runs g q x R w h

theorem Under.weaken {R : B K → Prop} {a : Code A B}
    (ha : Under g a x R r b) (hr : r ≤ s) (hb : b ≤ h) : Under g a x R s h := by
  obtain ⟨w,hw,hg⟩ := ha
  exact ⟨w,hw.trans hr,hg.weaken le_rfl hb⟩

theorem Under.runs {R : B K → Prop} {a : Code A B}
    (ha : Under g a x R (w:ℝ) h) : Runs g a x R w h := by
  obtain ⟨i,hi,hg⟩ := ha; exact hg.weaken (by exact_mod_cast hi) le_rfl

def Pays (g : Gauge K) (p : Flow A V) (x : A K) (P : ∀ i, V i K → ℝ → Prop) (h : ℕ) :=
  ∀ (W B : Wire) (no : Code W B) (next : ∀ i, Code (Both W (V i)) B)
    (e : W K) (R : B K → Prop) (r : ℝ) (b : ℕ),
    (∀ i y c, P i y c → Under g (next i) (e,y) R (r-c) b) →
    Under g (p W B no next) (e,x) R r (max h b)

namespace Pays

theorem weaken (hp : Pays g p x P h) (hh : h ≤ b) : Pays g p x P b :=
  fun _ _ no k e R r t hk =>
    (hp _ _ no k e R r t hk).weaken le_rfl (max_le_max hh le_rfl)

theorem change (hp : Pays g p x P h) (hf : ∀ i y c, P i y c → P' i y c) :
    Pays g p x P' h :=
  fun _ _ no k e R r t hk => hp _ _ no k e R r t fun i y c hi => hk _ _ _ (hf i y c hi)

theorem budget (hp : Pays g p x P h)
    (hf : ∀ i y c, P i y c → ∃ d, c ≤ d ∧ P' i y d) : Pays g p x P' h := by
  intro W B no k e R r t hk
  apply hp W B no k e R r t
  intro i y c hi
  obtain ⟨d,hd,he⟩ := hf i y c hi
  exact (hk i y d he).weaken (by linarith) le_rfl

theorem bind {f : ∀ i, Flow (V i) U} (hp : Pays g p x P h)
    (hf : ∀ i y c, P i y c → Pays g (f i) y (fun j z d => Q j z (c+d)) b) :
    Pays g (p.bind f) x Q (max h b) := by
  intro W B no k e R r t hk
  rw [max_assoc]
  apply hp W B no (fun i => f i W B no k) e R r _
  intro i y c hi
  apply hf i y c hi W B no k e R (r-c) t
  intro j z d hj
  exact (hk j z _ hj).weaken (by linarith) le_rfl

theorem bind_same {f : ∀ i, Flow (V i) U} (hp : Pays g p x P h)
    (hf : ∀ i y c, P i y c → Pays g (f i) y (fun j z d => Q j z (c+d)) h) :
    Pays g (p.bind f) x Q h := (hp.bind hf).weaken (max_le le_rfl le_rfl)

theorem of_flows {E : ∀ i, V i K → ℕ → Prop} (hp : Flows g p x E h)
    (hf : ∀ i y w, E i y w → P i y w) : Pays g p x P h := by
  intro W B no k e R r t hk
  obtain ⟨i,y,w,he,hu⟩ := hp W B no k e
  obtain ⟨u,hu',v,hv,hv'⟩ := hk _ _ _ (hf _ _ _ he)
  exact ⟨w+u,by push_cast; linarith,v,hu.finish hv,hv'⟩

theorem send {i : I} {a : Code A (V i)} {y : V i K}
    (he : Meets (a.run (height g) x) y w h) (hp : P i y w) :
    Pays g (Flow.send i a) x P h :=
  of_flows (E:=fun j z v => P j z v) (Flows.send he hp) (fun _ _ _ hi => hi)

theorem label {i : I} {P : I → A K → ℝ → Prop} (hp : P i x 0) :
    Pays g (Flow.label i) x P h :=
  send (V:=fun _ => A) (y:=x) (w:=0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (by simpa using hp)

end Pays
end Rank2.Local

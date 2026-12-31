import Rank2.Online.Program
import Rank2.UniformForest.Reflect

/-! Online evaluation of a forest fragment. The runtime label type
is small, even if the corresponding source label includes a finite
type or an entire dependent register layout. -/
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {α β : Type} {view : α → I} {next : β → J}
    {i : I} {a : A K} {x : Storage A K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}


abbrev Reply (V : I → Wire) (view : α → I) (K : Type) :=
  Option ((z : α) × Storage (V (view z)) K)

inductive Played (N c b : ℕ) (h : K → ℕ) (p : Flow A V) (a : A K)
    (view : α → I) (r : Run (Reply V view K)) : Prop where
  | fail {w : ℕ} (result : r.val = none) (path : Trace h p a w r.peak .fail)
      (paid : Credit N c b w r.work)
  | send {w : ℕ} {z : α} {v : Storage (V (view z)) K} {y : V (view z) K}
      (result : r.val = some ⟨z,v⟩) (path : Trace h p a w r.peak (.send (view z) y))
      (rep : Rep (N+w) (V (view z)) v y) (paid : Credit N c b w r.work)

namespace Played
variable {r : Run (Reply V view K)}

theorem mono (hp : Played N c b h p a view r) (hc : c ≤ c') (hb : b ≤ b') :
    Played N c' b' h p a view r := by
  cases hp with
  | fail hv ht hw => exact .fail hv ht (hw.mono hc hb)
  | send hv ht hx hw => exact .send hv ht hx (hw.mono hc hb)

theorem reflects {P : ∀ i, V i K → ℕ → Prop}
    (hp : Played N c b (height g) p a view r) (hf : Flows g p a P t) :
    ∃ (z : α) (v : Storage (V (view z)) K) (y : V (view z) K) (w : ℕ),
      r.val = some ⟨z,v⟩ ∧ P (view z) y w ∧ Rep (N+w) (V (view z)) v y ∧
      Credit N c b w r.work ∧ r.peak ≤ t := by
  cases hp with
  | fail _ ht _ => exact (ht.cannot_fail hf).elim
  | send hv ht hx hw =>
    obtain ⟨w,hs,h₁,h₂⟩ := ht.reflects hf
    exact ⟨_,_,_,w,hv,hs,hx.mono (Nat.add_le_add_left h₁ _),
      hw.extend (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₁) _)
        (Nat.add_le_add_left h₁ _),h₂⟩

theorem arrives {P : ∀ i, V i K → Prop}
    (hp : Played N c b (height g) p a view r) (hf : Arrives g p a P w t) :
    ∃ (z : α) (v : Storage (V (view z)) K) (y : V (view z) K),
      r.val = some ⟨z,v⟩ ∧ P (view z) y ∧ Rep (N+w) (V (view z)) v y ∧
      Credit N c b w r.work ∧ r.peak ≤ t := by
  obtain ⟨z,v,y,s,hv,⟨hs,h₁⟩,hx,hw,h₂⟩ := hp.reflects hf
  exact ⟨z,v,y,hv,hs,hx.mono (Nat.add_le_add_left h₁ _),
      hw.extend (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₁) _)
        (Nat.add_le_add_left h₁ _),h₂⟩

end Played

structure FF' (p : Flow A V) (view : α → I) (c b : ℕ) where
  run : ∀ {K : Type} [Field K] [DecidableEq K], (K → ℕ) → Storage A K → Run (Reply V view K)
  ok : ∀ {K : Type} [Field K] [DecidableEq K] {N : ℕ} (h : K → ℕ)
    {x : Storage A K} {y : A K}, Rep N A x y → Played N c b h p y view (run h x)
  same : ∀ {K : Type} [Field K] [DecidableEq K] (h g : K → ℕ) (x : Storage A K),
    Same (run h x) (run g x)

abbrev FF {I : Type} {V : I → Wire} (p : Flow A V) := FF' p id

end Rank2.Online

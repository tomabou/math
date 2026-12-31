import Rank2.Reduce.Service

/-! The public amortized service follows by composing the charged
stationary search with an ordinary preprocessor and a decoder. -/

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

open Forest Internal Code Elim
namespace Square
variable {h t r G N b₀ : ℕ} {g : Gauge K} [DecidableEq K]
    {Y Y' : Memory m p} {H L : ℕ[X]} {R R' : EntryTable m p K}
    {u₀ u' : Probe p K} {C' : Mid m K} {z : Fin d → K}
variable {f : Frame m p} {a : Fast.Labels d (2*m)} {j : Station.Project m p}
  {l uW : ℕ} {P₀ : ℕ[X]} {A₀ A₁ : Wire}
variable {j₀ : Memory m p → Station.Project m p} {k₀ : Next m p A₀ A₁}
  {e₀ : A₀ K} {Q₀ : A₁ K → Prop} {F₀ : Flat m K} {v₀ h₀ : ℕ}
  {D₀ D₁ ε : ℝ} {E : ℕ[X]}

def bill (m w t l : ℕ) := 20*w + endW m w t l

def highWater (E L H : ℕ[X]) (d m p G h : ℕ) :=
  layer m G h + E.eval (h+layer m G h+m+d) + afterH L H m p G h

theorem extra (hD : 0 < D₀) (he : (bill m w t l:ℝ) ≤ D₁*(width m:ℝ)^(9/4+ε))
    (hD₁ : 0 < D₁) (Y Y' : Memory m p) :
    0 ≤ Station.charge D₀ ε Y Y' ∧
    (bill m w t l:ℝ) + Station.charge D₀ ε Y Y' ≤ Station.charge (D₀+D₁) ε Y Y' := by
  unfold Station.charge
  constructor
  · positivity
  · rw [add_mul,add_comm (bill m w t l:ℝ)]
    refine add_le_add le_rfl (he.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right ?_) hD₁.le))
    positivity

theorem Safe.session {c : Code (Both (Bucket A₀ d m) (Station.Input d m p)) A₁}
    (hf : Safe f w G) (ha : Fast.LabelsOK a t H)
    (hj : ∀ Y, Station.Projects Y (j₀ Y) l L)
    (hs : Station.Serves Y D₀ ε E (receive f a j₀ k₀) c)
    (hD : 0 < D₀) (hD₁ : 0 < D₁)
    (he : (bill m w t l:ℝ) ≤ D₁*(width m:ℝ)^(9/4+ε))
    (hh : ∀ h, highWater E L H d m p G h ≤ P₀.eval (h+d+m)) :
    Serves Y (D₀+D₁) ε P₀ k₀ (.seq (send A₀ d f) c) := by
  intro K _ _ g h z B R x u e Q W b hz hb hr ho hk
  obtain ⟨hc,hd⟩ := hf.restart hz hb hr ho
  have h₀ := hh h
  unfold highWater at h₀
  let M := max (P₀.eval (h+d+m)) b
  have go (Y' : Memory m p) (C' : Mid m K) (R' : EntryTable m p K) (y : Fin m → K)
      (v : Probe p K)
      (hs' : Station.Result Y Y' g h (layer m G h) (atB B x) (atR B R x) x C' R' y v) :
      20*w ≤ W ∧ ∃ u : ℕ, (u:ℝ) + Station.charge D₀ ε Y Y' ≤ ((W-20*w:ℕ):ℝ) ∧
        Runs g (receive f a j₀ k₀ Y') ((e,z,B),C',R',y,v) Q u M := by
    obtain ⟨F,hF,hc'⟩ := hf.after ha (hj Y') hz hb hr ho hs'
    obtain ⟨i,hi,hi'⟩ := hk Y' y v F
      ⟨hF.kept,hF.progress,hF.valid,hF.exact,fun j => (hF.height j).trans (by omega)⟩
    obtain ⟨ha',he'⟩ := extra hD he hD₁ Y Y'
    unfold bill at he'
    have hl := le_trans (add_le_add_right he' (i:ℝ)) hi
    push_cast at hl
    have hw : 20*w ≤ W := by
      have h₁ : (20:ℝ)*w ≤ W := by
        linarith [Nat.cast_nonneg (α:=ℝ) i, Nat.cast_nonneg (α:=ℝ) (endW m w t l)]
      exact_mod_cast h₁
    refine ⟨hw,_,?_,(receive_ok hc' hi').weaken le_rfl ?_⟩
    · rw [Nat.cast_sub hw]; push_cast; linarith
    · unfold M; omega
  have hw : 20*w ≤ W := by
    by_contra hn
    obtain ⟨_,_,hf'⟩ := hs K g h _ z _ _ _ _ (e,z,B) (fun _ => False) 0 0 hd
      (fun Y' C R y v hu => (hn (go Y' C R y v hu).1).elim)
    exact hf'
  obtain ⟨v,hv,hv'⟩ := hs K g h _ z _ _ _ _ (e,z,B) Q (W-20*w) M hd
    (fun Y' C R y v hu => (go Y' C R y v hu).2)
  exact ⟨_,(Code.seq_meets (send_ok hc) hv).weaken (by omega) (by unfold M;omega),hv'⟩

end Square
end Rank2.Local

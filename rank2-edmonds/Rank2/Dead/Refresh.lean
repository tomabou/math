import Rank2.Dead.Init
/-! Both tree repairs with the cost bounded by the number of alterations. -/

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
open Finset
open scoped Classical
variable {s : Shelf m k} {f f' : Jobs m}

namespace Lens
variable {E E' : Finset (Line m)} {z : Fin d → K} {V V' : Line m → Line m → K}
  {a₀ b₀ y₀ : Index m K} {R : Fin (2*m) → Fin (2*m) → Fin (2*m)}
  {P₀ : ℕ[X]} {label : Fast.Labels d (2*m)}
open Internal Code
variable [DecidableEq K] {b : ℕ}
variable {X : Wire} {t₀ : Banks m K}



theorem bake_ok (ha : Fast.LabelsOK label w P₀) (hz : Stage.Alphabet g h z)
    (hb : Small g b B) (hu : ∀ i, height g (l'.raw i) ≤ b) (ht : colH b ≤ h)
    (hi : pairOK g h B l E t₀) (hd : Dropped l l') (he : l.flat.toRoute.dead ⊆ l'.flat.toRoute.dead)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    ∃ t, Meets ((bake label l.page l'.page E).run (height g) (((z,R),B,l'.raw),t₀)) t
      (186*m+cleanCount l l' E*fixW m w) (Keys.bump P₀ (2*m) h) ∧ pairOK g h B l' ∅ t := by
  obtain ⟨x,hx,hx'⟩ := Delta.recover_ok ha hz hb ht hi.1 he l'.raw R
  obtain ⟨y,hy,hy'⟩ := Delta.applyAll_ok ha hz hb hu ht hi.2 hd R
  let v : Std d m K := ((z,R),B,l'.raw)
  have h₁ : Meets ((.pair .fst (.seq .snd .fst) :
      Code (Edit d m) (Editor d m)).run (height g) (v,t₀)) (v,t₀.1) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((.pair .fst (.seq .snd .snd) :
      Code (Edit d m) (Editor d m)).run (height g) (v,t₀)) (v,t₀.2) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨(x,y),(pair_meets (seq_meets h₁ hx) (seq_meets h₂ hy)).weaken
    (by unfold cleanCount;rw [Nat.add_mul];omega) (by omega),hx',?_⟩
  rw [sdiff_empty]
  exact hy'

def disable (a : Fast.Labels d (2*m)) (u : Cover m) (_E : Finset T) (e : T) :
    Code (Edit d m) (Banks m) :=
  .pair (.seq .snd .fst)
    (.seq (.pair .fst (.seq .snd .snd)) (Delta.discard a u e))

omit [DecidableEq K] in
theorem one_le (E : Finset T) (e : T) (G : Finset T) :
    (diff (G \ E) (G \ insert e E)).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro i j hi hj
  simp only [diff,mem_union,mem_sdiff,mem_insert] at *
  have h₁ : i = e := by tauto
  have h₂ : j = e := by tauto
  exact h₁.trans h₂.symm

theorem disable_ok (ha : Fast.LabelsOK label w P₀) (hz : Stage.Alphabet g h z)
    (hb : Small g b B) (hu : ∀ i, height g (l.raw i) ≤ b) (ht : colH b ≤ h)
    (hi : pairOK g h B l E t₀) (e : T)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    ∃ t, Meets ((disable label l.page E e).run (height g) (((z,R),B,l.raw),t₀)) t
      (fixW m w) (Keys.bump P₀ (2*m) h) ∧ pairOK g h B l (insert e E) t := by
  obtain ⟨y,hy,hy'⟩ := Delta.discard_ok ha hz hb hu ht hi.2 e R
  let v : Std d m K := ((z,R),B,l.raw)
  have h₁ : Meets ((.seq .snd .fst :
      Code (Edit d m) (Index m)).run (height g) (v,t₀)) t₀.1 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((.pair .fst (.seq .snd .snd) :
      Code (Edit d m) (Editor d m)).run (height g) (v,t₀)) (v,t₀.2) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨_,(pair_meets h₁ (seq_meets h₂ hy)).weaken (by omega) (by omega),hi.1,hy'⟩

end Lens
end Rank2.Local

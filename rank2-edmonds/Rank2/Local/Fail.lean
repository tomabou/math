import Rank2.Local.Clip

/-! Lifting a *single* stored equation along an extension. -/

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

structure Eqn (m : ℕ) (K : Type) where
  l : Line m
  r : Line m
  c : K

def Eqn.Holds (t : Eqn m K) (a : T → K) := a t.l = t.c * a t.r

def Source (B : Mid m K) (D : Matrix T J K) (P : Area m) (t : Eqn m K) :=
  ∀ a, Clip B D P a → t.Holds a

variable {t : Eqn m K}

theorem Source.lift (h : Source B D P t) (hp : P ⊆ Q) : Source B D Q t :=
  fun _ ha => h _ (ha.mono hp)

theorem lead_on (hx : Within Q x) :
    Lead (proj Q K * B) x a i p ↔ Lead B x a i p := by
  constructor <;> rintro ⟨h,he⟩ <;> constructor <;>
    simp only [jet_on hx] at * <;> assumption

theorem Source.pair (h : Source B D P t) (hp : P ⊆ Q)
    (hx : Within Q x) (hy : Within Q y)
    (hd : ∀ j, y j ≠ 0 → ¬ Hits a j)
    (he : EarlierFree B x y a b p q) (hv : ¬ t.Holds (mark B x y a b p q)) :
    ¬ Clip B D Q a ∨ ¬ Clip B D Q b := by
  by_contra! hh
  have he' : EarlierFree (proj Q K * B) x y a b p q := by
    simpa only [EarlierFree,jet_on hx,jet_on hy] using he
  have ht := mark_ok (B:=proj Q K * B) (D:=proj Q K * D) hh.1 hh.2 hd he'
    (e:=t.l) (r:=t.r) (c:=t.c) (h.lift hp)
  apply hv
  have hu : mark (proj Q K * B) x y a b p q = mark B x y a b p q := by
    funext l
    have hb' : Border (proj Q K * B) x y a b p q l.1 ↔ Border B x y a b p q l.1 :=
      and_congr (lead_on hx) (lead_on hy)
    unfold mark
    by_cases hh' : Border B x y a b p q l.1
    · rw [ite_eq_left (hb'.mpr hh'),ite_eq_left hh',jet_on hx]
    · rw [ite_eq_right (mt hb'.mp hh'),ite_eq_right hh']
  rw [hu] at ht
  exact ht

def Has (B : Mid m K) (D : Matrix T J K) (Q : Area m) (x : Fin m → K) (i : Fin m) :=
  ∃ v, Clip B D Q v ∧ Hits v i ∧ ∀ j, x j ≠ 0 → ¬ Hits v j

theorem Source.cross (h : Source B D P t) (hp : P ⊆ Q)
    (hx : Within Q x) (hr : regular B (scales x))
    (hv : ¬ t.Holds (trail B x a)) (ha : Clip B D Q a)
    (hl : Has B D Q x t.l.1) (ht : t.c ≠ 0 → Has B D Q x t.r.1) : False := by
  have he := cross_at (B:=proj Q K * B) (D:=proj Q K * D)
    (e:=t.l) (r:=t.r) (c:=t.c) ha hl ht (h.lift hp) (chop hx (of_regular hr)).regular
  rw [trail_on hx hr] at he
  exact hv he

end Rank2.Local

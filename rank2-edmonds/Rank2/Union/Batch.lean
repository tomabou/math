import Rank2.Union.Insert

/-! Monotone extension, with an exact amortized bound for a whole list. -/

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
open Flat
variable {σ : Type} {g : Gauge K} {h : ℕ} {t : Ends m} {d : Change m}

namespace Book
open Large Large.Flow Code
open Internal (Cost Low)
variable {b b' b'' : Book m σ K} {r : Clause m σ}

structure Added (b b' : Book m σ K) (g : Gauge K) (h : ℕ)
    (E : (T → K) → Prop) (tags : Clause m σ → K → Prop) : Prop where
  sound : b'.Sound g h
  le : b'.left ≤ b.left
  prior : ∀ i r, b.recs i = some r → b'.recs i = some r ∧ b'.raw i = b.raw i
  new : ∀ i r, b.recs i = none → b'.recs i = some r → tags r (b'.raw i)
  rep : ∀ v, b'.flat.In v ↔ b.flat.In v ∧ E v

variable {E F : (Line m → K) → Prop} {S U : Clause m σ → K → Prop}

theorem Added.chain (h₁ : b.Added b' g h E S) (h₂ : b'.Added b'' g h F U) :
    b.Added b'' g h (fun v => E v ∧ F v) (fun r c => S r c ∨ U r c) where
  sound := h₂.sound
  le := h₂.le.trans h₁.le
  prior i r hi := by
    obtain ⟨he,hx⟩ := h₁.prior i r hi
    obtain ⟨hf,hy⟩ := h₂.prior i r he
    exact ⟨hf,hy.trans hx⟩
  new i r hi ht := by
    cases he : b'.recs i with
    | none => exact Or.inr (h₂.new i r he ht)
    | some t =>
      obtain ⟨hu,hv⟩ := h₂.prior i t he
      have he' : r = t := Option.some.inj (ht.symm.trans hu)
      rw [he',hv]
      exact Or.inl (h₁.new i t hi he)
  rep v := by rw [h₂.rep,h₁.rep,and_assoc]

theorem Added.map (a : b.Added b' g h E S)
    (he : ∀ v, E v ↔ F v) (hs : ∀ r c, S r c → U r c) : b.Added b' g h F U :=
  { a with new := fun i r hi hh => hs _ _ (a.new i r hi hh)
           rep := fun v => (a.rep v).trans (and_congr Iff.rfl (he v)) }

theorem Insert.added (hb : b.Sound g h) (hi : b.Insert r c b')
    (hc : height g c ≤ h) (hl : r.ends.link = true ↔ c ≠ 0) :
    b.Added b' g h (r.ends.eqn c).Holds (fun t z => t = r ∧ z = c) where
  sound := hi.sound hb hc hl
  le := hi.stay hb
  prior i t he := by
    cases hi with
    | skip => exact ⟨he,rfl⟩
    | take d hp =>
      have hn : i ≠ d.i := fun h' => by
        rw [h',sound_slot hb hp] at he; contradiction
      simp [put,hn,he]
  new i t he hu := by
    cases hi with
    | skip => rw [he] at hu; contradiction
    | take d hp =>
      by_cases hh : i = d.i
      · simp [put,hh] at hu ⊢; exact hu.symm
      · simp [put,hh,he] at hu
  rep _ := hi.rep hb

abbrev Stack (m : ℕ) (I : Type) := Both (Table I Scalar) (File m)

variable [Fintype I] [DecidableEq K]

def applyOne (a : Page m σ) (r : Clause m σ) (i : I) :
    Flow (Stack m I) (Stack m I) (Page m σ) :=
  let p : Code (Stack m I) (Input m) := .pair .snd (atIdx .fst i)
  ((Flow.exec p ()).bind (fun _ => enter a r)).keep.bind fun y =>
    exec (.pair (.seq .fst .fst) .snd) y

theorem applyOne_ok (hb : b.Sound g h) (x : I → K) (i : I)
    (hc : ∀ i, height g (x i) ≤ h) (hl : r.ends.link = true ↔ x i ≠ 0) :
    ∃ b', b.Insert r (x i) b' ∧
      Holds (applyOne b.page r i) (height g) (x,b.file) (x,b'.file) b'.page
        (34+(58*m+2)*(b.left-b'.left)) (tax m h) := by
  obtain ⟨b',hi,he⟩ := enter_ok hb (hc i) hl
  have hm : Meets ((.pair .snd (atIdx .fst i) : Code (Stack m I) _).run (height g) (x,b.file))
      (b.file,x i) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hn : Meets ((.pair (.seq .fst .fst) .snd : Code (Both (Stack m I) (File m)) _).run
      (height g) ((x,b.file),b'.file)) (x,b'.file) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht := (((exec_spec hm ()).bind (f:=fun _ => enter b.page r) he).keep)
  exact ⟨b',hi,(ht.bind (f:=fun y => exec (.pair (.seq .fst .fst) .snd) y)
      (exec_spec hn _)).weaken (by omega) (by omega)⟩

end Book
end Rank2.Local

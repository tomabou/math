import FastLDMI.Global.Delivery.Frame

/-! # One bucket applied to a positive number of persistent targets -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}
variable [DecidableEq K] {g : Tag} {H : List Tag} {Z : Matrix V W K}
    (cfg : Config T K v w M m β γ R S) (ok : Suitable M R γ S l)
    (target : Common l C) (pivot : t ∈ l) (cols : n = C.card) (nz : 0 < n)
    (small : n ≤ a)

def bucket (T : MM.Seed) (v : Axis V) (w : Axis W) (M m n : ℕ)
    (C : Finset V) (t : Stage V K) (P : List (Shot V W K)) (g : Tag)
    (Z : Matrix V W K) := do
  let L ← Pulse.fst g
  let p ← Pulse.snd g
  let q ← ref (t.order p)
  let u ← prepare v C g P
  Inventory.scatter T v w C M L n m q u Z

theorem bucket_width' (l : Pack V K) (A : Matrix V W K) (g : Tag) (C : Finset V) :
    ((clip (generated l A) g).map (term C)).length ≤ mass l := by
  rw [List.length_map]
  exact (List.length_filter_le ..).trans (mass_width ..)

include cfg ok target pivot cols nz small in
theorem bucket_ok (h : g.1 ∈ S) (A Z : Matrix V W K) :
    (bucket T v w M m n C t (generated l A) g Z).Ensures
      (Parcel.Total C ((clip (generated l A) g).map (term C)) Z)
      (rowTime β γ R M g.1 a m n l) := by
  let P := generated l A
  let q := t.order g.2
  let J := (clip P g).map (term C)
  have c : J.length ≤ γ*(R+11)*(M*g.1) := by
    unfold J; rw [List.length_map]; exact bucket_count ok A g
  have z := Inventory.scatter_ok (e:=γ * count l g.1) (frame cfg cols nz small h) c (spread q C (clip P g))
    (bill_cap ok target pivot A g) Z
  have pay : (prepare v C g P).time ≤ 3+mass l*(97+M^2*14) := by
    apply (prepare_le ..).trans
    have r : P.length ≤ mass l := mass_width ..
    have := cfg.small
    gcongr
  have r := subtotal (n:=n) cfg.fuel.pos cfg.budget cfg.base (bucket_width' l A g C)
    m a g.1 R (count l g.1)
  let u := 20000*β*Inventory.allowance M g.1 a n m (γ*(R+11)) J.length (γ*count l g.1)
  apply Ensures.mono (n:=2+1+(2+1+(2+(3+mass l*(97+M^2*14)+1+u))))
  · unfold bucket
    apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    apply local_read
    apply Pulse.fixed (prepare_val ..) pay
    exact z
  apply le_trans _ r
  change _ ≤ 20+_+u
  omega

end
end FastLDMI.Global.Delivery

import Rank2.Direct.Order
import Rank2.Direct.Collision

/-! The equality graph sees a *single* obstructing vector, assembled from
leading terms at sites with the two prescribed orders. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal
variable {v u a b : Line m → K} {e r : Line m}
variable {p q n k : ℕ}

open scoped Classical

def Border (B : Matrix T T K) (x y : Fin m → K) (a b : T → K) (p q : ℕ) (i : Fin m) :=
  Lead B x a i p ∧ Lead B y b i q

def mark (B : Matrix T T K) (x y : Fin m → K) (a b : T → K) (p q : ℕ) (r : T) : K :=
  if Border B x y a b p q r.1 then jet B x a p r else 0

variable {c : K}

theorem mark_left (ha : Quiet B D a) (hb : Quiet B D b)
    (hdis : ∀ j, y j ≠ 0 → ¬ Hits a j)
    (he : EarlierFree B x y a b p q)
    (hl : ∀ v, Quiet B D v → v e = c * v r) (he₀ : mark B x y a b p q e ≠ 0) :
    mark B x y a b p q e = c * mark B x y a b p q r := by
  by_cases h : e = r ∧ c = 1
  · rw [h.1,h.2,one_mul]
  obtain ⟨s,hs⟩ := (class_or_free B D e.1).resolve_right (by
    intro hf
    have ht := hl _ (hf e.2)
    change (Pi.single e (1:K) : T → K) e = c * (Pi.single e (1:K) : T → K) r at ht
    by_cases hh : e = r
    · exact h ⟨hh,by simpa [hh] using ht.symm⟩
    · simp [Pi.single_eq_of_ne (Ne.symm hh)] at ht)
  have hm : Border B x y a b p q e.1 := by
    by_contra hh; simp [mark,hh] at he₀
  obtain ⟨hu,hv⟩ := hs.meet ha hb hdis he hm.1 hm.2
  have eu : cut (jet B x a p) s e ≠ 0 := by simpa [cut,hs.mem,mark,hm] using he₀
  have hh := hl _ (hu.quiet hs ha)
  have hr : cut (jet B x a p) s r ≠ 0 := fun h' => eu (by rw [hh,h',mul_zero])
  have ht := hs.line (hu.quiet hs ha) (hv.quiet hs hb)
  rw [cut2,cut2] at ht
  have hmr : Border B x y a b p q r.1 :=
    ⟨hu.lead hr,hv.lead (ht.carry hv.ne hr)⟩
  simpa [cut,hs.mem,(cut_hit hr).1,mark,hm,hmr] using hh

theorem mark_ok (ha : Quiet B D a) (hb : Quiet B D b)
    (hdis : ∀ j, y j ≠ 0 → ¬ Hits a j)
    (he : EarlierFree B x y a b p q)
    (hl : ∀ v, Quiet B D v → v e = c * v r) :
    mark B x y a b p q e = c * mark B x y a b p q r := by
  by_cases hh : mark B x y a b p q e = 0
  · rw [hh]
    by_contra hn
    obtain ⟨hc,hr⟩ := mul_ne_zero_iff.mp (Ne.symm hn)
    have ht := mark_left ha hb hdis he (c:=c⁻¹)
      (fun v hv => by rw [hl _ hv,inv_mul_cancel_left₀ hc]) hr
    exact hr (by rw [ht,hh,mul_zero])
  exact mark_left ha hb hdis he hl hh

theorem Border.hit (h : Border B x y a b p q i) : Hits (mark B x y a b p q) i := by
  obtain ⟨c,hc⟩ := h.1.hit
  exact ⟨c,by simpa [mark,h] using hc⟩
end Rank2.Reach

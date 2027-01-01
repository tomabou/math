import FastLDMI.Thaw.Init

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Thaw
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
variable [DecidableEq K]

theorem restore_ok (F : Setup T K v v M β R) (w₀ : Unroll.Path P U s)
    (e : Bounded s (R*M)) (h : k ≤ v.len) (A : Matrix V V K) :
    (restore T v (List.ofFn s) A).Ensures
      (fun B => B = lower (List.ofFn s).reverse A) (cost M β R) := by
  have d : Peel.Convex s univ := fun _ _ _ _ _ _ _ _ _ => mem_univ _
  have j : (univ : Finset (Fin k)).card ≤ v.len := by simpa using h
  have a := run F w₀ d e (j.trans F.base) j A
  rw [items,tape_all] at a
  have x := labels_le v (List.ofFn s).reverse
  rw [List.length_reverse,List.length_ofFn] at x
  have y := rev_time (List.ofFn s) []
  rw [List.length_ofFn] at y
  have z := rev_val (List.ofFn s) []
  rw [List.append_nil] at z
  unfold restore
  exact (local_read (Pulse.fixed z y.le (Pulse.fixed (labels_val ..) x a))).mono (cap F s h)

theorem for_list (F : Setup T K v v M β R) (w₀ : Unroll.Path P U r.get)
    (e : Bounded r.get (R*M)) (h : r.length ≤ v.len) (A : Matrix V V K) :
    (restore T v r A).Ensures (fun B => B = lower r.reverse A) (cost M β R) := by
  simpa only [List.ofFn_get] using restore_ok F w₀ e h A

end
end FastLDMI.Thaw

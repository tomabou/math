import FastLDMI.Thaw.Chain
import FastLDMI.Thaw.Cost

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

theorem chain_le (F : Setup T K v v M β R) (y : 0 < C.card) (t : ListOK C r)
    (h : r.length ≤ R*M) (A : Matrix V V K) :
    (chain T v C.card C r A).time ≤ rate M β R C.card r.length := by
  have q := External.root_le (C.card-1)
  have x := pending_le v A t.rev ((List.length_reverse ..).le.trans h)
  have s := pending_count v A r.reverse
  rw [List.length_reverse] at x s
  have z := narrow F y (L:=(pending v A r.reverse).val)
    (s.le.trans (Nat.mul_le_mul_left _ h)) A
  rw [s] at z
  simp only [chain,dim,Thaw.extract,bind_time,bind_val,minus,plus,External.root_val,rev_time,rev_val,List.append_nil]
  unfold span at z
  apply le_trans _ (chain_budget F y (F.all C) h)
  omega

theorem group_list (w₀ : Unroll.Path P U s) (t : Latest J u) :
    ListOK (s u).scope (tape s (part s J u)) := by
  intro o v
  obtain ⟨a,e,rfl⟩ := List.mem_map.mp v
  have k := w₀.step a
  exact ⟨Peel.sub w₀ t ((mem_sort _).mp e),k.hub,Veil.pivot k,fun _ z => k.mask z⟩

theorem head_ok (F : Setup T K v v M β R) (w₀ : Unroll.Path P U s) (t : Latest J u)
    (d : Peel.Convex s J) (h : Bounded s (R*M)) (A : Matrix V V K) :
    (chain T v (s u).scope.card (s u).scope (tape s (part s J u)) A).Ensures
      (fun B => B = lower (tape s (part s J u)) A)
      (rate M β R (s u).scope.card (part s J u).card) := by
  have x := scope_nonempty w₀ u
  have y := group_list w₀ t
  obtain ⟨_,_,z,_,_⟩ := to_window w₀ t d
  refine ⟨chain_val F x y A,?_⟩
  have p := chain_le F x y (tape_length.le.trans (size_cut h z)) A
  rwa [tape_length] at p

end
end FastLDMI.Thaw

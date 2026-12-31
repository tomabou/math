import NR53.PackGrid
import NR53.PackCover

/-! The width of the full recovery page follows from the number of physical rows and the total number of axes. The proof covers every ordinary answer. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Rack
variable {π σ : Fin x.n → ℤ} {v : Mem ℤ} {c : Mem ℕ} {d : Deck}
open Recovery.Book Recovery.Extract
variable {g : Grid F} {p m : ℕ} {a : Mem Pointer} {B : Recovery.Book F}
variable {b : Argument F} {r : Register F} {z : Region} {f : ℕ → Option z.H}
  {y : Ordinary.Answer}

section

omit [Field F] in
theorem top_quota (h : Book.size b = x.n) (e : (sheet b).1 = x.n)
    (u : ∀ i : Fin x.n, (sheet b).row i.val = x.row i.val)
    (n : x.n ≤ z.N) (b₀ : x.n ≤ z.d) (t : (marked x).card ≤ z.c) :
    Quota b z 0 := by
  let Y := (marked x).image Fin.val
  have c : Y.card ≤ z.c := card_image_le.trans t
  have y (i : ℕ) (p : i < x.n) (a : (sheet b).row i = true) : i ∈ Y :=
    mem_image.mpr ⟨⟨i,p⟩,mem_filter.mpr ⟨mem_univ _,(u ⟨i,p⟩).symm.trans a⟩,rfl⟩
  refine ⟨h.trans_le n,by omega,by omega,fun i g _ => by omega,?_,?_,?_⟩
  · rintro (_|_)
    · exact ⟨range x.n,by simpa using n,fun i w => mem_range.mpr (w.1.trans_eq e)⟩
    · exact ⟨Y,c.trans (Nat.le_add_left _ _),fun i w => y i (w.1.trans_eq e) w.2.1⟩
  · rintro (_|_)
    · exact ⟨range x.n,by simpa using b₀,fun i w _ => mem_range.mpr (w.1.trans_eq e)⟩
    · exact ⟨Y,c,fun i w _ => y i (w.1.trans_eq e) w.2.1⟩
  · exact ⟨Y,Nat.le_succ_of_le c,fun i w k _ _ => y i (w.trans_eq h) k⟩

omit [Field F] in
theorem from_link (e : (sheet b).1 = Book.size b) (q : Links (sheet b) z f) :
    Links (fill b y) z f := by
  refine ⟨q.live,q.parent,?_,?_⟩
  · intro i t c p
    have u : i < Book.size b := t
    rw [(data_fill u).2.1]
    exact q.variableAt i (u.trans_eq e.symm) c p
  · intro i t j u g
    have a : i < Book.size b := t
    have w : j < Book.size b := u
    rw [(data_fill a).2.2.1,(data_fill w).2.2.1] at g
    exact q.separate i (a.trans_eq e.symm) j (w.trans_eq e.symm) g

end

/-! The recovery root pays only for the packed matrix inherited from the solver, its two extra slots, and the component pointers touched in this run. -/
structure Fits (x : Board) (r : Register F) (z : Region) (f : ℕ → Option z.H) : Prop where
  rows : (marked x).card ≤ z.c
  span : x.n ≤ z.N
  low : x.n ≤ z.d
  budget : r.1.1 = z.m
  names : r.1.2 ≤ z.N
  valid : Links (x.deck r.2.1 id) z f

theorem Fits.budgeted (h : Fits x r z f) (g : Grid F) (y : Ordinary.Answer) :
    Budgeted (feed (x.packet g r) y) z f := by
  refine ⟨?_,?_,⟨0,?_⟩,?_,h.budget,h.names,rfl⟩
  · rw [input_feed,x.input_at]
    exact ⟨Nat.zero_lt_one,Nat.zero_lt_one,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
      fun i e => (Nat.not_lt_zero _ e).elim⟩
  · rw [input_feed,x.input_at]
    exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.succ_le_succ (Nat.zero_le _),
      Nat.succ_le_succ (Nat.zero_le _)⟩
  · apply top_quota _ _ _ h.span h.low h.rows
    · exact size_feed.trans (x.size_at g r)
    · rw [sheet_feed]; exact x.size_at g r
    · intro i
      rw [sheet_feed,(data_fill (i.isLt.trans_eq (x.size_at g r).symm)).1,x.sheet_at]
      exact (reads _ _ _).row i
  · rw [sheet_feed]
    apply from_link
    · rw [x.sheet_at,x.size_at];rfl
    · rw [x.sheet_at];exact h.valid

end NR53.Packing

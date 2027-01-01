import FastLDMI.TS2.Buckets.Sort

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Compress
noncomputable section
namespace Buckets

open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le restrict_val restrict_time)
variable {V : Type} [DecidableEq V] {n l j k : ℕ} {L M : List V}
    {w : V → ℕ} {D : Finset V} {x y : V} {d : Axis V}


abbrev Marks (V : Type) := ℕ × ℕ × (V → ℕ)

def step (w : V → ℕ) (i : V) (z : Marks V) := do
  let q ← Pulse.fst z
  let t ← Pulse.snd z
  let h ← Pulse.fst t
  let u ← Pulse.snd t
  let p ← read w i
  let b ← Pulse.lt q p
  let l ← test b (fun _ => plus h 1) (fun _ => ref h)
  let a ← put u i l
  let v ← Pulse.join l a
  Pulse.join p v

def next (v q a : ℕ) := if q < v then a+1 else a

theorem step_val (w : V → ℕ) (i : V) (z : Marks V) :
    (step w i z).val =
      (w i,next (w i) z.1 z.2.1,Function.update z.2.2 i (next (w i) z.1 z.2.1)) := by
  simp [step,Pulse.fst,Pulse.snd,Pulse.read,Pulse.lt,test_val,plus,put,Pulse.join,next]

theorem step_time (w : V → ℕ) (i : V) (z : Marks V) :
    (step w i z).time ≤ 40 := by
  simp only [step,bind_time,test_time]
  split <;> exact Nat.le_of_ble_eq_true rfl

structure Monotone (w : V → ℕ) (L : List V) (z : Marks V) : Prop where
  top : ∀ m, (∀ j ∈ L, w j ≤ m) → z.1 ≤ m
  height : z.2.1 ≤ z.1
  strict : 0 < z.1 → 0 < z.2.1
  upto : ∀ i ∈ L, z.2.2 i ≤ z.2.1
  sees : ∀ l, 0 < l → l ≤ z.2.1 → ∃ i ∈ L, z.2.2 i = l
  pos : ∀ i ∈ L, 0 < w i → 0 < z.2.2 i
  low : ∀ i ∈ L, z.2.2 i ≤ w i
  smaller : ∀ i ∈ L, z.2.2 i = z.2.1 → w i = z.1
  higher : ∀ i ∈ L, ∀ j ∈ L, w i < w j → z.2.2 i < z.2.2 j

theorem Monotone.push {z : Marks V} (a : Monotone w L z) (t : x ∉ L)
    (g : ∀ i ∈ L, w i ≤ w x) : Monotone w (x::L) (step w x z).val := by
  rw [step_val]
  let k := next (w x) z.1 z.2.1
  let u := Function.update z.2.2 x k
  have ux : u x = k := Function.update_self ..
  have eq (i) (m : i ∈ L) : u i = z.2.2 i :=
    Function.update_of_ne (show i ≠ x from fun h => t (h ▸ m)) ..
  have l := a.top _ g
  have m : z.2.1 ≤ k ∧ k ≤ z.2.1+1 ∧ k ≤ w x ∧ (0 < w x → 0 < k) ∧
      (k = z.2.1 → w x = z.1) := by
    unfold k next
    have := a.height
    have := a.strict
    split <;> omega
  obtain ⟨v,b,y,d,p⟩ := m
  change Monotone w (x::L) (w x,k,u)
  refine ⟨fun _ h => h _ List.mem_cons_self,y,d,?_,?_,?_,?_,?_,?_⟩
  · intro i e
    rcases List.mem_cons.mp e with rfl|e
    · exact ux.le
    exact (eq i e).le.trans ((a.upto i e).trans v)
  · intro s n h
    by_cases j : s = k
    · exact ⟨x,List.mem_cons_self,ux.trans j.symm⟩
    obtain ⟨i,e,o⟩ := a.sees s n (by change s ≤ k at h;omega)
    exact ⟨i,List.mem_cons_of_mem _ e,(eq _ e).trans o⟩
  · intro i e
    rcases List.mem_cons.mp e with rfl|e
    · simpa only [ux] using d
    change 0 < w i → 0 < u i
    rw [eq _ e]
    exact a.pos i e
  · intro i e
    rcases List.mem_cons.mp e with rfl|e
    · exact ux.le.trans y
    exact (eq _ e).le.trans (a.low i e)
  · intro i e h
    rcases List.mem_cons.mp e with rfl|e
    · rfl
    have r := a.upto _ e
    have q : z.2.2 i = k := (eq _ e).symm.trans h
    exact (a.smaller _ e (by omega)).trans (p (by omega)).symm
  intro i ei j fj h
  rcases List.mem_cons.mp ei with rfl|e
  · rcases List.mem_cons.mp fj with rfl|f
    · exact (lt_irrefl _ h).elim
    exact (not_lt.mpr (g _ f) h).elim
  rcases List.mem_cons.mp fj with rfl|f
  · have b := a.upto _ e
    have z' : z.2.2 i < k := by
      by_contra! l
      have c := (a.smaller _ e (by omega)).trans (p (by omega)).symm
      exact (ne_of_lt h c).elim
    exact (eq _ e).le.trans_lt (z'.trans_le ux.ge)
  exact (eq _ e).le.trans_lt ((a.higher _ e _ f h).trans_le (eq _ f).ge)

end Buckets

end
end FastLDMI.TS2

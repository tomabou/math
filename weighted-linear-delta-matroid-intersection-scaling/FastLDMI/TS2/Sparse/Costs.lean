import FastLDMI.TS2.Sparse.Build

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Sparse

open Compress Projection Refill
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r x : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)} {d : Axis V}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {ρ : Fin l → V} {α : V ≃ Fin n} {δ : MM.Bank}

variable {mix : Fin n → Fin l → K} {Z : Patch V K m}
    {W : Matrix V (Fin m) K}

variable {v : V → ℕ}

def charges (x : V) (s : Slots V) (e : Fin m → V) (Z : Patch V K m) (i : V) :=
  if i = x then 0 else Compress.score s.height (Z.support e i)

theorem spent (z : s.Total B f) (v : Patch.Valid s h x w B f e Z)
    (i : V) : charges x s e Z i < Fintype.card V + 1 ∧
      (0 < charges x s e Z i ↔ i ∈ univ.erase x) := by
  by_cases t : i = x
  · simp [charges,t]
  have m : i ∈ (Z.result e x).indices := mem_erase.mpr ⟨t,mem_univ _⟩
  have u : s.Allowed (Z.support e i) :=
    ⟨by rw [z.all]; exact subset_univ _,v.done.valid i m⟩
  have p : 0 < Compress.score s.height (Z.support e i) :=
    sum_pos (fun _ h => price_pos z.toValid u h)
      (nonempty_iff_ne_empty.mpr (v.done.used z i m))
  rw [charges,if_neg t]
  exact ⟨Nat.lt_succ_of_le (score_max z.toValid u),iff_of_true p m⟩

theorem ranked (z : s.Total B f) (u : Patch.Valid s h x w B f e Z)
    (d : Axis V) :
    Priority (univ.erase x) (Compress.score s.height ∘ Z.support e)
      (Buckets.rank d (d.len+1) (charges x s e Z)).val ∧
    (Buckets.rank d (d.len+1) (charges x s e Z)).time ≤ 53+124*d.len := by
  obtain ⟨a,b⟩ := Buckets.rank_ok (n:=d.len+1) (w:=charges x s e Z)
    (fun i => by rw [Axis.length_eq];exact (spent z u i).1) (fun i => (spent z u i).2) d
  refine ⟨⟨a.pos,a.packed,?_,?_⟩,by omega⟩
  · intro i t
    simpa only [charges,if_neg (mem_erase.mp t).1] using a.smaller i t
  intro i ti j tj p
  exact a.higher i ti j tj (by
    rw [charges,charges,if_neg (mem_erase.mp ti).1,if_neg (mem_erase.mp tj).1]
    exact p)

def charge (d : Axis V) (a : Axis (Fin m)) (x : V) (s : Slots V) (e : Fin m → V)
    (u : Finset V) (q : V → Finset (Fin m)) (i : V) := do
  let k ← Pulse.equal d i x
  test k (fun _ => ref 0) fun _ => do
    let t ← read q i
    let b ← Pulse.sumOn a t fun j => do
      let l ← read e j
      read s.height l
    let p ← Pulse.bit u i
    test p (fun _ => ref b) fun _ => do
      let h ← read s.height i
      Pulse.plus h b

theorem charge_time (d : Axis V) (a : Axis (Fin m)) (x : V) (s : Slots V)
    (e : Fin m → V) (u : Finset V) (q : V → Finset (Fin m)) (i : V) :
    (charge d a x s e u q i).time ≤ 27+a.len*23 := by
  have y : (Pulse.sumOn a (q i) (fun j => do let l ← read e j; read s.height l)).time ≤ _ :=
    Pulse.sumOn_le a _ (n:=7) (fun _ => le_rfl)
  simp only [charge,bind_time,Pulse.equal,test_time,ref_time,Pulse.read,Pulse.bit,Pulse.plus]
  simp only [Pulse.read] at y
  split_ifs <;> omega

end Sparse

end
end FastLDMI.TS2

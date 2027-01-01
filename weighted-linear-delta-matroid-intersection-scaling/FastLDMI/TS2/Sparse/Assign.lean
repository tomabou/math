import FastLDMI.TS2.Sparse.Costs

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

theorem charge_val (d : Axis V) (a : Axis (Fin m)) (r : Patch.Valid s h x w B f e Z)
    (i : V) :
    (charge d a x s e Z.active Z.part i).val = charges x s e Z i := by
  have q (t : Finset (Fin m)) :
      Compress.score s.height (t.image e) = ∑ j ∈ t, s.height (e j) :=
    sum_image r.inj.injOn
  simp only [charge,bind_val,Pulse.equal,test_val,decide_eq_true_eq,ref_val,Pulse.bit,
    Pulse.sumOn_val,Pulse.read,Pulse.plus,charges,Patch.support]
  by_cases k : i = x
  · simp [k]
  by_cases b : i ∈ Z.active
  · simp [k,b,q]
  have z : i ∉ (Z.part i).image e := fun t => b (r.core ▸ image_subset_image (subset_univ _) t)
  simp only [if_neg k,if_neg b]
  unfold Compress.score
  rw [sum_insert z,sum_image r.inj.injOn]

def assign (d : Axis V) (a : Axis (Fin m)) (x : V) (s : Slots V) (e : Fin m → V)
    (u : Finset V) (q : V → Finset (Fin m)) := do
  let b ← tab d (charge d a x s e u q)
  let n ← Pulse.plus d.len 1
  Buckets.rank d n b

theorem assign_ok (d : Axis V) (a : Axis (Fin m)) (z : s.Total B f)
    (r : Patch.Valid s h x w B f e Z) :
    let y := assign d a x s e Z.active Z.part
    Priority (univ.erase x) (Compress.score s.height ∘ Z.support e) y.val ∧
      y.time ≤ 62+d.len*(155+m*23) := by
  have h := tab_le d (charge_time d a x s e Z.active Z.part)
  rw [Axis.length_eq a,Fintype.card_fin] at h
  obtain ⟨b,c⟩ := ranked z r d
  have g : (tab d (charge d a x s e Z.active Z.part)).val = charges x s e Z :=
    funext (charge_val d a r)
  simp only [assign,bind_val,bind_time,Pulse.plus,g]
  exact ⟨b,by linarith⟩

theorem ready (z : s.Total B f) (r : Patch.Valid s h x w B f e Z)
    {v : V → ℕ} (p : Priority (univ.erase x) (Compress.score s.height ∘ Z.support e) v) :
    Patch.Ready s h x w B f e {Z with priority := v} := by
  have b := r.done
  have q : Optimal s w B f univ x (Patch.result e {Z with priority := v} x) :=
    ⟨b.root,b.indices,b.sub,b.valid,b.exact,b.best⟩
  refine ⟨⟨r.core,r.inj,r.rim,r.hit,r.only,r.side,q⟩,p,?_⟩
  intro h
  rw [h] at q
  exact weighted q z p

end Sparse

end
end FastLDMI.TS2

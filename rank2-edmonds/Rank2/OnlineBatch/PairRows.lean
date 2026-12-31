import Rank2.OnlineBatch.Delivery

/-! Assemble both numbered rows of each variable without a membership
search or a Cartesian product of ambient sets. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large
variable {m : ℕ}

def pairRows : List (Fin m) → Run (List (Line m))
  | [] => .step [] 8
  | i::l =>
    let t := pairRows l
    ⟨(i,0)::(i,1)::t.val,t.work+24,0⟩

theorem pairRows_eq (l : List (Fin m)) :
    pairRows l = .step (l ×ˢ ([0,1] : List (Fin 2))) (24*l.length+8) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [pairRows,ih,List.length_cons,Nat.mul_succ,Run.step]
    rfl

theorem rows_nodup (G : Finset (Fin m)) :
    (pairRows (orderedRun G).val).val.Nodup := by
  rw [pairRows_eq,(orderedRun_ok G).1]
  exact (nodup_ordered _).product (by decide)

def rows (G : Finset (Fin m)) : Run (Finset (Line m)) :=
  let u := orderedRun G
  let t := pairRows u.val
  ⟨⟨t.val,rows_nodup G⟩,u.work+t.work+16,max u.peak t.peak⟩

theorem rows_eq (G : Finset (Fin m)) : (rows G).val = coords G := by
  ext ⟨i,j⟩
  change (i,j) ∈ (pairRows (orderedRun G).val).val ↔ _
  have h : j ∈ ([0,1] : List (Fin 2)) := (by decide : ∀ j : Fin 2, j ∈ [0,1]) j
  simp only [pairRows_eq,Run.step,(orderedRun_ok G).1,List.mem_product,h,and_true,
    mem_ordered,in_coords]

theorem rows_work (G : Finset (Fin m)) :
    (rows G).work+32 ≤ listCost 1 (coords G).card := by
  have h := (orderedRun_ok G).2.1
  have hl : 2 ≤ limit G.card := by unfold limit;omega
  have hs := Nat.mul_le_mul_right G.card hl
  refine le_trans ?_ (listCost_mono le_rfl (show G.card ≤ (coords G).card by rw [coords_size];omega))
  simp only [rows,pairRows_eq,Run.step,(orderedRun_ok G).1,length_ordered,listCost,
    Nat.one_mul,Nat.mul_succ (512*_),Nat.mul_assoc 512]
  rw [Nat.mul_assoc 256] at h
  omega

theorem rows_peak (G : Finset (Fin m)) : (rows G).peak=0 := by
  simp only [rows,pairRows_eq,Run.step,(orderedRun_ok G).2.2,Nat.max_zero]

end Rank2.Online.Batch

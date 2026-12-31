import Rank2.Direct.Moments

/-! Partition the entire space of silent rows simultaneously. -/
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

def Quiet (B : Matrix T T K) (D : Matrix T J K) (v : T → K) :=
  Silent (replicateRow Unit v) B D

def blanket (B : Matrix T T K) (D : Matrix T J K) : Matrix {v // Quiet B D v} T K :=
  of fun v r => v.val r

theorem quiet_iff (A : Matrix I T K) :
    Silent A B D ↔ ∀ i, Quiet B D (A.row i) := by
  constructor
  · intro h i
    unfold Quiet Silent
    dsimp only
    ext p q
    exact congrArg (fun W : Matrix I J _ => W i q) h
  · intro h
    unfold Silent
    dsimp only
    ext p q
    exact congrArg (fun W : Matrix Unit J _ => W () q) (h p)

theorem full_quiet (B : Matrix T T K) (D : Matrix T J K) : Silent (blanket B D) B D :=
  (quiet_iff _).2 fun i => i.property

theorem Two.row (h : Two A B D s) (p : I) :
    Two (replicateRow Unit (A.row p)) B D s := by
  intro F _ f x y hx hy
  ext _ q
  have he := congrArg (fun W : Matrix I J F => W p q) (h F f x y hx hy)
  simp only [mixed,outL,moveL,Matrix.mul_apply,Matrix.add_apply,Matrix.map_apply,
    Matrix.replicateRow_apply,Matrix.zero_apply] at he ⊢
  exact he

def FreeAt (B : Matrix T T K) (D : Matrix T J K) (i : Fin m) :=
  ∀ c, Quiet B D (Pi.single (i,c) 1)

structure ClassAt (B : Matrix T T K) (D : Matrix T J K) (i : Fin m) (s : Support m) : Prop where
  mem : s i = true
  split : ∀ {v}, Quiet B D v → Two (replicateRow Unit v) B D s
  line : ∀ {v u}, Quiet B D v → Quiet B D u → Parallel (cut v s) (cut u s)

theorem of_parallel (h : Narrow (blanket B D) s) (hv : Quiet B D v) (hu : Quiet B D u) :
    Parallel (cut v s) (cut u s) := by
  rintro ⟨i,c⟩ ⟨j,d⟩
  cases ei : s i <;> cases ej : s j <;> simp [cut,ei,ej]
  exact (h i j ei ej c d ⟨v,hv⟩ ⟨u,hu⟩).trans (mul_comm _ _)

theorem class_or_free (B : Matrix T T K) (D : Matrix T J K) (i : Fin m) :
    (∃ s, ClassAt B D i s) ∨ FreeAt B D i := by
  obtain ⟨P,hp⟩ := (full_quiet B D).pattern
  cases hi : P.active i with
  | true =>
    left
    refine ⟨P.slice (P.label i),Plan.mem.mpr ⟨hi,rfl⟩,fun {v} hv => ?_,fun hv hu => ?_⟩
    · exact (classes (full_quiet B D) hp _).row ⟨v,hv⟩
    · exact of_parallel (narrow hp _) hv hu
  | false =>
    rcases hp.inactive _ hi with h|h
    · left
      let s : Support m := fun j => decide (j = i)
      have he : ∀ j, P.active j = true → s j = false := by
        intro j hj
        simp only [s,decide_eq_false_iff_not]
        rintro rfl
        simp [hj] at hi
      refine ⟨s,by simp [s],fun {v} hv => ?_,fun hv hu => of_parallel ?_ hv hu⟩
      · exact (unions (full_quiet B D) hp (fun _ => false) he).row ⟨v,hv⟩
      · intro j k hj hk c d
        have hj' : j = i := of_decide_eq_true hj
        have hk' : k = i := of_decide_eq_true hk
        subst j k
        exact sp_parallel _ _ (B:=B) (by rw [h d]; exact Parallel.zero _)
    · right
      intro c
      exact single_silent _ (h c)

theorem ClassAt.project (h : ClassAt B D i s) (hv : Quiet B D v) :
    Quiet B D (cut v s) := by
  have hh := (quiet_iff _).mp (h.split hv).left ()
  rw [← cut_row] at hh
  exact hh

theorem ClassAt.fixes (h : ClassAt B D i s) (hv : Quiet B D v) (he : v (i,0) ≠ 0 ∨ v (i,1) ≠ 0)
    (hu : Quiet B D u) (hz : ∀ c, u (i,c) = 0) :
    cut u s = 0 := by
  have he' : ∃ c, v (i,c) ≠ 0 := he.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  obtain ⟨c,hc⟩ := he'
  funext r
  have hl := h.line hv hu (i,c) r
  rw [show cut v s (i,c) = v (i,c) by simp [cut,h.mem],
    show cut u s (i,c) = 0 by simp [cut,h.mem,hz],mul_zero] at hl
  exact (mul_eq_zero.mp hl).resolve_left hc

end Rank2.Reach

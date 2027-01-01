import FastLDMI.Tier.Trial.Answer

/-! # Writing the paired masks and the single border column per request -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}

variable {L₀ : Finset V} {A : Polar.Change (Fin m) K}
  {E₀ : Finset (Fin (k+k))} {G₀ G₁ : Square K m k}
  {i₀ j₀ : Fin k}

variable {D₀ J₀ : Finset (Fin m)} {b h : Fin m}
  {Y₀ : Rect K k (GridSize m k)} {W₀ : Rect K k m}

open Tier.Emit (ordinal ordinal_len)

def physicalBit (e : V ≃ Fin m) (F : Jobs V K k) (D : Finset (Fin m))
    (i : Fin k) (x : Fin m) : Pulse Bool := do
  let s ← Pulse.read F i
  let r ← ref s.item
  let u ← ref r.scope
  let w ← ref e.symm
  let v ← Pulse.read w x
  let a ← bit D x
  let b ← bit u v
  Batch.both a b

def supports (e : V ≃ Fin m) (F : Jobs V K k) (D : Finset (Fin m)) :=
  tab (ordinal k) fun i => tab (ordinal (GridSize m k))
    (combine (physicalBit e F D i) (localBit F i))

def principal (F : Jobs V K k) (D : Finset (Fin m)) :=
  tab (ordinal (GridSize m k)) (combine (bit D) (globalBit F))

def columns (X : Square K m k) : Pulse (Rect K k (GridSize m k)) :=
  fill (ordinal k) (ordinal (GridSize m k)) fun i j => do
    let t ← other k i
    let z ← other m t
    Pulse.cell X j z

def compile (e : V ≃ Fin m) (F : Jobs V K k) (X : Square K m k)
    (D : Finset (Fin m)) := do
  let s ← supports e F D
  let z ← columns X
  ref (Odd.Problem.mk X s z)

section
omit [Fintype V] [Field K]

theorem physicalBit_val (e : V ≃ Fin m) (F : Jobs V K k) (D : Finset (Fin m))
    (i : Fin k) (x : Fin m) :
    (physicalBit e F D i x).val ↔ x ∈ restricted e (F i) D := by
  simp [physicalBit,Pulse.read,bit,both_val]

theorem physicalBit_time (e : V ≃ Fin m) (F : Jobs V K k) (D : Finset (Fin m))
    (i : Fin k) (x : Fin m) : (physicalBit e F D i x).time ≤ 64 := by
  simp [physicalBit,Pulse.read,bit,both_time]

theorem supports_val (e : V ≃ Fin m) (F : Jobs V K k) (D : Finset (Fin m)) :
    (supports e F D).val = fun i => marks (restricted e (F i) D) (descendants F i) := by
  funext i a
  exact combine_val (physicalBit_val e F D i) (localBit_val F i) a

theorem supports_time (e : V ≃ Fin m) (F : Jobs V K k) (D : Finset (Fin m)) :
    (supports e F D).time ≤ 4+k*(8+GridSize m k*84) := by
  refine (tab_le (ordinal k) (n:=4+GridSize m k*84) ?_).trans (by rw [ordinal_len]; linarith)
  intro i
  exact (tab_le (ordinal (GridSize m k))
    (combine_time (physicalBit_time e F D i) (localBit_time F i))).trans (by rw [ordinal_len])

omit [DecidableEq V] in
theorem principal_val (F : Jobs V K k) (D : Finset (Fin m)) :
    (principal F D).val = top F D := by
  funext a
  exact combine_val (fun x => by simp [bit]) (globalBit_val F) a

omit [DecidableEq V] in
theorem principal_time (F : Jobs V K k) (D : Finset (Fin m)) :
    (principal F D).time ≤ 4+GridSize m k*52 := by
  exact (tab_le (ordinal (GridSize m k))
    (combine_time (l:=bit D) (fun _ => by simp [bit]) (globalBit_time F))).trans
    (by rw [ordinal_len])

theorem columns_time (X : Square K m k) :
    (columns X).time ≤ 6+k*(8+GridSize m k*23) := by
  refine (fill_time (ordinal k) (ordinal (GridSize m k)) (n:=19) ?_).trans ?_
  · exact fun _ _ => le_rfl
  rw [ordinal_len,ordinal_len]

theorem compile_val (e : V ≃ Fin m) (F : Jobs V K k) (X : Square K m k)
    (D : Finset (Fin m)) : (compile e F X D).val = questions e F X D := by
  rw [compile,bind_val,supports_val]
  rfl

theorem compile_time (e : V ≃ Fin m) (F : Jobs V K k) (X : Square K m k)
    (D : Finset (Fin m)) (t : k ≤ m) : (compile e F X D).time ≤ 384*(m+1)^2 := by
  simp only [compile,bind_time,ref_time]
  have u := supports_time e F D
  have v := columns_time X
  unfold GridSize at u v
  nlinarith [Nat.mul_le_mul_right m t,Nat.pow_le_pow_left t 2]

end

def project (e : V ≃ Fin m) (F : Jobs V K k) (Y : Rect K k (GridSize m k)) :=
  fill (ordinal k) (ordinal m) fun i j => do
    let s ← Pulse.read F i
    let t ← ref s.item
    let u ← ref t.scope
    let w ← ref e.symm
    let v ← Pulse.read w j
    let a ← bit u v
    test a (fun _ => do
      let x ← ref (Fin.castAdd (k+k) j)
      Pulse.cell Y i x) (fun _ => ref 0)

omit [Fintype V] in
theorem project_val (e : V ≃ Fin m) (F : Jobs V K k) (Y : Rect K k (GridSize m k)) :
    (project e F Y).val = cropped e F Y := by
  simp only [project,fill_val,bind_val,Pulse.read,ref_val,bit,test_val,decide_eq_true_eq,
    cell_val,cropped]

omit [Fintype V] in
theorem project_time (e : V ≃ Fin m) (F : Jobs V K k) (Y : Rect K k (GridSize m k))
    (t : k ≤ m) : (project e F Y).time ≤ 40*(m+1)^2 := by
  refine (fill_time (ordinal k) (ordinal m) (n:=32) ?_).trans ?_
  · intro i j
    simp only [bind_time,Pulse.read,ref_time,bit,test_time,cell_time]
    split <;> decide
  rw [ordinal_len,ordinal_len]
  nlinarith [Nat.mul_le_mul_right m t]

end
end FastLDMI.Tier.Trial

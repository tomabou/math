import FastLDMI.Redo.Pack

/-! # The paid P3 call, with support-sensitive and dense cost bounds -/
open Matrix Finset LDMI
namespace FastLDMI.Redo
open Polar Arbor Unroll Replay Response MM MM.Schur TimeSplit Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {n k : ℕ}
  {P : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {S T B C ε : ℝ} {g : Kernels} {N M u : ℕ}

def cropRows (d : Axis V) (e : V ≃ Fin n) (s : Fin k → Event V K) (Y : Rect K k n) :=
  fill (slots k) d fun i j => do
    let r ← read s i
    let t ← ref r.scope
    let b ← bit t j
    test b (fun _ => do
      let z ← read e j
      cell Y i z) (fun _ => ref 0)

omit [Fintype V] in
theorem cropRows_val (d : Axis V) (e : V ≃ Fin n) (s : Fin k → Event V K) (Y : Rect K k n) :
    (cropRows d e s Y).val = cropped e s Y := by
  simp only [cropRows,fill_val,bind_val,Pulse.read,ref_val,bit,test_val,decide_eq_true_eq,
    cell_val,cropped]
  rfl

theorem cropRows_time (d : Axis V) (e : V ≃ Fin n) (s : Fin k → Event V K)
    (Y : Rect K k n) (h : k ≤ n) : (cropRows d e s Y).time ≤ 32*(n+1)^2 := by
  refine (fill_time (slots k) d (n:=23) ?_).trans ?_
  · intro i j
    simp only [bind_time,Pulse.read,ref_time,ref_val,bit,test_time,cell_time]
    split <;> decide
  rw [slots_len,size d e]; nlinarith [Nat.mul_le_mul_right n h]

omit [Fintype V] [Field K] in
theorem cover (e : V ≃ Fin n) (A : Matrix V V K) (D : Finset V)
    (s : Fin k → Event V K) (R : Matrix (Fin k) V K) (i : Fin k) :
    Schur.mask ((problem e A D s R).sets i) ⊆ D.image e := by
  intro j h; rw [problem_set] at h
  exact mem_image.mpr ⟨_,(mem_inter.mp h).2,e.apply_symm_apply _⟩

def requests (B C ε : ℝ) (N k r u M : ℕ) : Adapt.Mode → ℕ
  | .short => Odd.service B C ε N*N*(k+1+2*M*r)
  | .dense => Odd.service B C ε N*N*((k+1+r)*u)

variable [DecidableEq K]

def solve (d : Axis V) (e : V ≃ Fin n) (g : Kernels) (A : Matrix V V K) (D : Finset V)
    (s : Fin k → Event V K) (R : Matrix (Fin k) V K) := do
  let p ← pack e A D s R
  let h ← ref g.wide
  let b ← ref g.menu
  let v ← invoke (Odd.forest h b p)
  cropRows d e s v

theorem kernel (e : V ≃ Fin n) (w : Path P D s) (p : Alt P.mat)
    (j : Realizes g ε S T B C) (h : k ≤ n) (f : n+2 ≤ N) (z : N ≤ M^2)
    (r : N ≤ u^4) (mode : Adapt.Mode) :
    let t := problem e P.mat D s (forms w)
    let b := Odd.forest g.wide g.menu t
    t.Gives b.value ∧ b.cost ≤ requests B C ε N k D.card u M mode := by
  have y := family w e p
  have v := cover e P.mat D s (forms w)
  have l : k ≤ N := by omega
  have a : (D.image e).card = D.card := card_image_of_injective _ e.injective
  cases mode with
  | short =>
    have t := Odd.forest_thin j y l f _ v z
    rw [a] at t; exact t
  | dense =>
    have t := Odd.forest_wide j y l f _ v r
    rw [a] at t; exact t

theorem solve_spec (d : Axis V) (e : V ≃ Fin n) (w : Path P D s) (p : Alt P.mat)
    (j : Realizes g ε S T B C) (h : k ≤ n) (f : n+2 ≤ N) (z : N ≤ M^2)
    (r : N ≤ u^4) (mode : Adapt.Mode) :
    let t := solve d e g P.mat D s (forms w)
    Answers w t.val ∧ t.time ≤ 110*(n+1)^2 + requests B C ε N k D.card u M mode := by
  obtain ⟨t,b⟩ := kernel e w p j h f z r mode
  simp only [solve,bind_val,bind_time,invoke_val,invoke_time,ref_val,ref_time,pack_val,
    cropRows_val]
  refine ⟨answers w t,?_⟩
  have c := cropRows_time d e s (Odd.forest g.wide g.menu (problem e P.mat D s (forms w))).value h
  have a := pack_time e P.mat D s (forms w) h
  linarith [show 0 < (n+1)^2 by positivity]

end
end FastLDMI.Redo

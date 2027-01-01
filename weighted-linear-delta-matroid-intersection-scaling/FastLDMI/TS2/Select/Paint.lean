import FastLDMI.TS2.Select.Record

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Select

open Oracle Recursive
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] [DecidableEq K] {m n k c l N C : ℕ}
    {w : Fin m → ℕ} {Q : Fin n → Finset (Labels m)}
    {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f y : Fin m → K}
    {X : Matrix (Fin n) (Fin m) K} {P : Front.Picks (Fin n) K m}
    {D : Finset (Fin m)} {R : Finset (Fin n)}
    {o : Axis (Fin n)} {a : Axis (Fin m)}
    {i : Fin n} {j : Fin P.length} {u b : Fin m}

variable {L : List (Fin m)} {Y : List (Fin n)} {l₀ : Fin m → Fin n}

def slots (a : Axis (Fin m)) (u : Fin m) :=
  Pulse.mask a fun i => do
    let v ← Pulse.equal a i u
    Pulse.neg v

theorem slots_val (a : Axis (Fin m)) (u : Fin m) : (slots a u).val = univ.erase u := by
  ext i
  simp [slots,Pulse.mask_val,Pulse.neg_val,Pulse.equal]

theorem slots_time (a : Axis (Fin m)) (u : Fin m) : (slots a u).time ≤ 4+m*11 := by
  refine (Pulse.mask_le a (n:=7) ?_).trans ?_
  · intro i
    simp [Pulse.equal,Pulse.neg,Pulse.test_time]
  rw [Axis.length_eq,Fintype.card_fin]

def paint (a : Axis (Fin m)) (u : Fin m) (i : Fin n) (Q : Fin n → Finset (Labels m))
    (X : Matrix (Fin n) (Fin m) K) (P : Front.Picks (Fin n) K m) := do
  let D ← slots a u
  let W ← names a i P D
  let F ← take a W Q
  let Y ← Projection.pull a W X
  let h ← tab a fun _ => ref (0 : ℕ)
  let _ ← ref D
  let _ ← ref h
  let _ ← ref Y
  let _ ← ref F
  ref (Record.mk D h (Matrix.of Y) F)

theorem paint_ok (t : Picked s B f w N Q X P) (a : Axis (Fin m)) (u : Fin m) (i : Fin n) :
    Compress.Optimal s w B f univ u (paint a u i Q X P).val ∧
      (paint a u i Q X P).time ≤ 48+105*m+7*m^2 := by
  have k : (univ.erase u).card = P.length := by
    rw [card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin]
    have := t.card
    omega
  obtain ⟨z,p⟩ := names_ok a i k
  let W := (names a i P (univ.erase u)).val
  have i₀ := slots_time a u
  have i₁ := take_time a W Q
  have i₂ := Projection.pull_time a W X
  have i₃ := tab_le a (p:=fun _ => ref (0:ℕ)) (n:=1) (fun _ => le_rfl)
  rw [Axis.length_eq,Fintype.card_fin] at i₂ i₃
  simp only [paint,bind_val,bind_time,ref_time,ref_val,slots_val,take_val,Projection.pull_val,
    tab_val]
  refine ⟨t.keep z,?_⟩
  unfold W at *
  linarith

end Select

end
end FastLDMI.TS2

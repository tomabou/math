import FastLDMI.TS2.Program.First

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Program

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C S : Finset V} {D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin a}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

open Small Isle Moves
variable {Q R : Queue a K}

open Pulse (fill fill_val fill_time cell cell_val cell_time mask mask_val mask_le)
open Compress
variable {t : Twig V K} {s : Store V K} {v : Axis V}
    {N T w : ℕ} {u : V ≃ Fin a}

open Output Planner
variable {b : Ambient.Layout V}

theorem dense_grid (u : V ≃ Fin a) : Grid All u.symm u :=
  ⟨⟨u.symm.injective,fun _ => trivial,fun i _ => ⟨u i,u.symm_apply_apply i⟩⟩,u.apply_symm_apply⟩

/-- The ordinary solver reuses its actual compact-store addresses. Only
the proof of the codomain's cardinality changes. -/
def supplied (u : V ≃ Fin a) : Ambient.Layout V :=
  ⟨u.trans (finCongr (by rw [Fintype.card_congr u,Fintype.card_fin]))⟩

theorem supplied_val (u : V ≃ Fin a) (i : V) : ((supplied u).pos i).val = (u i).val :=
  rfl

def roots (v : Axis V) (u : V ≃ Fin a) (s : Store V K) := do
  let C ← mask v fun _ => ref true
  let x ← ref s.toBed
  let c ← ref s.nodes
  let Q ← ref []
  children (supplied u) (emitTree (supplied u) u.symm u a) C x c Q

theorem roots_ok (l : o.Valid false a E) (p : Alt P.mat) (i : Honest P)
    (z : Arbor.Forest P All s L) (v : Axis V) (u : V ≃ Fin a) :
    (roots v u s).Ensures (Target o false E (Plain P s.toBed L u))
      (Volume.plan (Fintype.card V) a) := by
  have g : Good o false E u.symm u All P := ⟨l,dense_grid u,p,i⟩
  rw [←all_axes] at z
  have b : (univ : Finset V).card = a := by
    rw [card_univ,Fintype.card_congr u,Fintype.card_fin]
  have y : ∀ j, (part univ s.m j).card ≤ a := by
    intro j
    exact (card_le_card (smaller _ _ j)).trans b.le
  let d := supplied u
  have c := children_ok g (emit_ok g d a) (fun _ _ => trivial) z.stored y d []
  have q := (c.post fun _ t => forest z.toSurface t).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Volume.charge z.toSurface b)) _)
  have f : (mask v (fun _ => ref true)).val = univ := by
    ext j; simp [mask_val,Axis.mem_bits]
  unfold roots
  apply Pulse.Ensures.mono
  · apply Pulse.fixed f (mask_le v (n:=1) fun _ => le_rfl)
    apply Pulse.local_read
    apply Pulse.local_read
    apply Pulse.local_read
    exact q
  rw [Axis.length_eq]
  apply le_trans _ (price ..)
  unfold rate;omega

end Program

end
end FastLDMI.TS2

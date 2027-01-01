import FastLDMI.TS2.Program.Prices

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

def area (b : Ambient.Layout V) (d : Fin a → V) (γ : V → Fin a) :=
  Ambient.mask b fun i => do
    let j ← read γ i
    let y ← read d j
    Ambient.equal b y i

theorem area_ok (g : Grid D d γ) (b : Ambient.Layout V) :
    (area b d γ).Ensures (fun C => inside C = D ∧ C.card = a)
      (6+19*Fintype.card V) := by
  constructor
  · have w : inside (area b d γ).val = D := by
      funext i
      simp only [inside,area,Ambient.mask_val,bind_val,Pulse.read,Ambient.equal_val,decide_eq_true_eq]
      exact propext ⟨fun h => h ▸ g.span.mem _,fun h => g.right h⟩
    have q : Span (inside (area b d γ).val) d := by rw [w]; exact g.span
    exact ⟨w,by rw [←Spoke.card q,Fintype.card_fin]⟩
  unfold area
  apply le_trans (Ambient.mask_le b (n:=11) (fun _ => le_rfl))
  rw [Ambient.length_eq]
  omega

theorem price (a v : ℕ) :
    200*(v+1)+8000*(v+1)*Volume.count a ≤ Volume.plan v a := by
  unfold Volume.plan
  rw [mul_add (10000*(v+1)),mul_one,mul_assoc 8000,mul_assoc 10000]
  omega

def first (b : Ambient.Layout V) (d : Fin a → V) (γ : V → Fin a) (h : V)
    (t : Twig V K) := do
  let C ← area b d γ
  let Q ← ref []
  emitTree b d γ a C h t Q

theorem first_ok (g : Good o true E d γ D P) (z : Real P D h q L t)
    (b : Ambient.Layout V) :
    (first b d γ h t).Ensures (Target o true E (Star P D h q L d))
      (30*(Fintype.card V+1)+rate V*Volume.count a) := by
  unfold first
  apply Pulse.Ensures.then_le (area_ok g.grid b) (m:=2+rate V*Volume.count a)
  · omega
  rintro C ⟨rfl,e⟩
  apply Pulse.local_read
  have y := emit_ok g b a (fun _ h => h) e.le z []
  exact (y.post fun _ w => tree g.grid e w).mono (Nat.mul_le_mul_left _ (Volume.tree e))

end Program

end
end FastLDMI.TS2

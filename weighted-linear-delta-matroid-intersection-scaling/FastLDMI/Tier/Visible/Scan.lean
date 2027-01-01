import FastLDMI.Tier.Visible.Reveal

/-! # All odd bordered tests use one partial grid, leaving the complete pivot input intact -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Visible
open Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


variable [DecidableEq K]

def scan (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (G : Square K m k) := do
  let B ← duplicate G
  Pass.run true t r e D F (reveal F e D) B

def scanFee (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (H : ℕ) :=
  7+GridSize m k*(8+GridSize m k*11) + Pass.fee r.len (idle t e D F) (rate D F H)

theorem scan_spec (g : Regular t F) (b : covered F H) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) {R : Matrix V V K} (a : Alt R) :
    let p := scan t r e D F (middle t r e D F R)
    Ready t e D F 0 p.val (Stream.result r e F R) ∧ p.time ≤ scanFee t r e D F H := by
  have q := middle_alt t r e D F a
  have z : Ready t e D F k (middle t r e D F R) (middle t r e D F R) :=
    ⟨q,q,fun _ _ _ => rfl,fun _ _ v => virgin.begin g r v R⟩
  have p := run_spec true t r e D F (reveal F e D) (Ready t e D F)
    (Pass.edit r e F) (rate D F H) (P:=idle t e D F)
    (fun _ => by simp [serves]) (fun _ _ _ u v => v.skip u)
    (fun i _ _ u v => ⟨v.step g r u,reveal_time (g.good i) b e D _⟩) _ _ z
  simp only [scan,bind_val,bind_time,duplicate_val,grouped g r e D,scanFee]
  exact ⟨p.1,Nat.add_le_add (by
    have h := duplicate_time (middle t r e D F R)
    unfold GridSize at *
    omega) p.2⟩

end
end FastLDMI.Tier.Visible

import FastLDMI.External.Square

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.External
open Arbor Polar Isle Unroll Small Shear Batched Pulse Small.Code
noncomputable section
variable {V K W U : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {C D : Finset V} {P Q : Input V K} {h i j : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {r s : List (Event V K)}
  {t n B c k β : ℕ} {e : U → V} {φ : Finset V → Bool} {m : V → V}
  {A : Matrix V W K} {E F H : Matrix W V K} {b : Bool}
  {v : Axis V} {w : Axis W} {G : MM.Kernels} {p : Packet V W K}
  {o : W → V → Pulse K}

def zeros (v : Axis V) (w : Axis W) (K : Type) [Field K] := do
  let r ← tab w (fun _ => ref (0:K))
  let A ← tab v (fun _ => ref r)
  ref (Matrix.of A)

@[simp] theorem zeros_val (v : Axis V) (w : Axis W) (K : Type) [Field K] :
    (zeros v w K).val = 0 := rfl

theorem zeros_le (v : Axis V) (w : Axis W) (K : Type) [Field K] :
    (zeros v w K).time ≤ 11+5*(v.len+w.len) := by
  simp only [zeros,bind_time,ref_time]
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right
    (tab_le w (n:=1) (fun _ => le_rfl)) _)
    (Nat.add_le_add_right (Nat.add_le_add_right (tab_le v (n:=1) (fun _ => le_rfl)) _) _))
  omega

def panel (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Event V K)) (k t : ℕ) (b : Bool) := do
  let A ← zeros v w K
  let p ← take v w C D s r k t b A
  let y ← snd p
  snd y

def Maps (C : Finset V) (L M : Matrix V V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span (inside C) e →
    M.submatrix e e = L.submatrix e e

theorem panel_ok (u : Rate v w G K C D n β) (j : Enabled C D s r c) (b : Bool) :
    (panel v w C D s r (3*(c*D.card)) (Armed.threshold C.card D.card) b).Ensures
      (Maps C (transport b (Shade.mask D s c) r)) (16100*unit c β n C D) := by
  have h := take_ok u j b (zeros v w K).val
  constructor
  · intro U _ _ e a
    exact compressed h.1.done a (j.border b)
  simp only [panel,bind_time,snd]
  have := h.2
  have := zeros_le v w K
  have := u.size.rows
  have := u.size.ground
  have := u.wide c
  have := u.pos c
  omega

theorem Maps.congr (g : Maps C L M) (a : i ∈ C) (b : j ∈ C) : M i j = L i j := by
  classical
  exact congrFun (congrFun (g (Span.subtype _)) ⟨i,a⟩) ⟨j,b⟩

theorem Maps.paired (g : Maps C L M) (d : Veil.Paired C m L) : Veil.Paired C m M :=
  fun i a j b p => d i a j b (by rwa [← g.congr a b])


end
end FastLDMI.External

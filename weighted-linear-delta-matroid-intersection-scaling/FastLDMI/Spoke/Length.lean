import FastLDMI.Spoke.Budget

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

open Tick

theorem sizes (u : Row H l r) (d : Axis V) :
    l.length = H.card ∧ r.length = Hᶜ.card ∧ l.length+r.length = d.len := by
  have x : l.toFinset = H := by ext; simp [u.major]
  have y : r.toFinset = Hᶜ := by ext; simp [u.minor]
  have a := List.toFinset_card_of_nodup u.long
  have b := List.toFinset_card_of_nodup u.short
  rw [x] at a; rw [y] at b
  exact ⟨a.symm,b.symm,by rw [←a,←b,card_add_card_compl,d.length_eq]⟩

def triple (r : List V) :=
  Pulse.walk (fun x (_ : V) => Pulse.plus x 3) 3 r

omit [Fintype V] [DecidableEq V] in
theorem triple_ok (r : List V) : (triple r).val = 3*(r.length+1) ∧
    (triple r).time ≤ 10*(r.length+1) := by
  constructor
  · unfold triple
    rw [Pulse.walk_val]
    suffices h : ∀ x : ℕ, r.foldl (fun a _ => a+3) x = x + 3*r.length by
      rw [show (fun a (_ : V) => (Pulse.plus a 3).val) = (fun a _ => a+3) from rfl,h];omega
    induction r with
    | nil => simp
    | cons i l ih => intro x;rw [List.foldl_cons,ih,List.length_cons];omega
  exact (Pulse.walk_le (p := fun x (_ : V) => Pulse.plus x 3) (n := 3)
    (fun _ _ => le_refl _) 3 r).trans (by omega)

theorem estimate (d : Axis V) (u : Row H l r) (s : State V K) :
    bank r s + 3*(r.length+1)*(room d r l false+8)+2 ≤
      50000*(d.len+1)*(r.length+1) := by
  have p := (sizes u d).2.2
  have q := (card_le_univ s.todo).trans_eq d.length_eq.symm
  have t : room d r l false + 8 ≤ 15000*(d.len+1) := by
    simp only [room,credit,Bool.false_eq_true,if_false];omega
  have k := Nat.mul_le_mul_left (3*(r.length+1)) t
  have g := Nat.mul_le_mul_left (4500*(r.length+1)) q
  unfold bank
  ring_nf at k g ⊢
  omega


end
end FastLDMI.Spoke

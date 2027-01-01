import FastLDMI.Ridge.Program

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Ridge
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Crossing
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable [DecidableEq K]

def pieces (b : Bool) (r : List (Event V K)) :=
  (if b then r else r.reverse).map (move b)

def prices (b : Bool) (r : List (Event V K)) (q : V → ℤ) :=
  if b then q else bottom r q

def pack (v : Axis V) (b : Bool) (r : List (Event V K)) (q : V → ℤ) :=
  test b (fun _ => do
    let l ← moves v b r
    Pulse.join l q)
    (fun _ => do
      let t ← rev r []
      let l ← moves v b t
      let x ← scan v t q
      Pulse.join l x)

theorem pack_ok (v : Axis V) (b : Bool) (r : List (Event V K)) (q : V → ℤ) :
    (pack v b r q).Ensures (fun z => z = (pieces b r,prices b r q))
      (100*(r.length+1)*(v.len+1)) := by
  refine ⟨?_,?_⟩
  · cases b <;> simp only [pack,test_val,bind_val,rev_val,List.append_nil,moves_val,
      scan_val,Bool.false_eq_true,if_false,if_true] <;> rfl
  cases b <;> simp only [pack,test_time,bind_time,rev_val,rev_time,List.append_nil,Pulse.join,
    Bool.false_eq_true,if_false,if_true]
  · have u := moves_le v false r.reverse
    have y := scan_le v r.reverse q
    rw [List.length_reverse] at u y
    nlinarith
  nlinarith [moves_le v true r]

theorem packed (e : Stack C r q f) (b : Bool) :
    Chain C (pieces b r) (prices b r q) f := by
  cases b
  · exact e.down
  · exact e.up

@[simp] theorem pieces_length : (pieces b r).length = r.length := by
  cases b <;> simp [pieces]

theorem product_moves (b : Bool) (r : List (Event V K)) :
    product (r.map (move b)) = Shear.seq b (fun _ => false) r.reverse := by
  induction r with
  | nil => rfl
  | cons o r ih =>
    rw [List.map_cons,product,ih,List.reverse_cons]
    simp [Shear.seq,operation,move,Shear.map]

def action (b : Bool) (r : List (Event V K)) :=
  if b then (r.map Veil.act).prod⁻¹ else (r.map Veil.act).prod

theorem product_pieces (g : ListOK C r) (b : Bool) :
    product (pieces b r) = action b r := by
  cases b
  · change product (r.reverse.map (move false)) = (r.map Veil.act).prod
    rw [product_moves,List.reverse_reverse]
    have u := seq_false g.rev (fun _ => false)
    simpa [Veil.forward,Veil.choose] using u
  change product (r.map (move true)) = (r.map Veil.act).prod⁻¹
  rw [product_moves,seq_true g.rev]
  unfold Veil.forward
  rw [List.reverse_reverse]; rfl

end
end FastLDMI.Ridge

import FastLDMI.Window.Spool.Plate

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Spool
open MM Queue Session Arms.Dag
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m g : V → V} {q : V → ℤ}
  {l : ℤ} {f : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}
open Foil

def pack (v : Axis V) (C J : Finset V) (x : V → V → Result K) :=
  let y := Rack.frame v C J fun i j => Pulse.invoke (x i j)
  (⟨y.val,y.time+steps [.read,.read,.read,.read,.read,.write]⟩ : Result (Matrix V V K))

theorem pack_price (n d u : ℕ) (h : 0 < d)
    (p : u ≤ (200+2*(1+n+32))*d) : u+6 ≤ (300+2*n)*d := by
  have j := Nat.mul_le_mul_right d (show 200+2*(1+n+32) + 6 ≤ 300+2*n by omega)
  rw [Nat.add_mul _ 6] at j
  omega

theorem pack_ok (v : Axis V) (w : Rack.Frame C J B) (x : V → V → Result K)
    (p : ∀ i j, (x i j).value = B i j) (u : ∀ i j, (x i j).cost ≤ n) :
    (pack v C J x).value = B ∧
    (pack v C J x).cost ≤ (300+2*n)*(v.len+1+C.card*J.card) := by
  simp only [pack,steps,List.length_cons,List.length_nil]
  constructor
  · apply Rack.frame_val (M:=B) v w
    exact p
  apply pack_price n (v.len+1+C.card*J.card) _ (by omega)
  apply Rack.frame_le v C J
  exact fun i j => Nat.add_le_add_left (u i j) 1

def readCut (C : Finset V) (B : Matrix V V K) (i j : V) :=
  (⟨inside C B i j,steps [.read,.read,.read,.read,.read,.read,.jump,.jump,
    .read,.read,.read,.read,.read,.write]⟩ : Result K)

def readLive (C : Finset V) (m : V → V) (s : Live V K) (i j : V) :=
  let a := Tray.entry true s.tray i j
  (⟨if i ∈ C ∧ j ∈ C ∧ m i ≠ m j then a.value else 0,a.cost+
    steps [.read,.read,.read,.read,.read,.read,.jump,.jump,.read,.read,.read,
      .read,.read,.read,.jump,.read,.read,.read,.write]⟩ : Result K)

theorem readLive_ok (u : Hot n b s) (C : Finset V) (m : V → V) (i j : V) :
    (readLive C m s i j).value = inside C (remainder m (s.table true)) i j ∧
      (readLive C m s i j).cost ≤ 70*(b+1) := by
  obtain ⟨y,p⟩ := u.query.entry_ok u.budget true i j
  simp only [readLive,y,steps,List.length_cons,List.length_nil]
  refine ⟨?_,by omega⟩
  by_cases h : m i = m j
  · simp [inside,remainder_between _ _ _ _ h,h]
  simp [inside,remainder,diagonal_out h,h,Live.table]

theorem pack_cut (v : Axis V) (w : Rack.Frame C J (inside C B)) :
    (pack v C J (readCut C B)).value = inside C B ∧
    (pack v C J (readCut C B)).cost ≤ 328*(v.len+1+C.card*J.card) :=
  pack_ok v (B:=inside C B) w _ (n:=14) (fun _ _ => rfl) (fun _ _ => le_rfl)

theorem pack_live (u : Hot v.len b s) (w : Rack.Frame C J (inside C (remainder m (s.table true)))) :
    (pack v C J (readLive C m s)).value = inside C (remainder m (s.table true)) ∧
    (pack v C J (readLive C m s)).cost ≤ (300+2*(70*(b+1)))*(v.len+1+C.card*J.card) :=
  pack_ok v (B:=inside C (remainder m (s.table true))) w _
    (fun i j => (readLive_ok u C m i j).1) (fun i j => (readLive_ok u C m i j).2)

def readForm (v : Axis V) (s : Live V K) (r : V) :=
  fill v fun j => Tray.entry false s.tray r j

theorem form_ok (u : Hot v.len b s) (r : V) :
    (readForm v s r).value = s.table false r ∧
      (readForm v s r).cost ≤ 7+v.len*(30*(2*b+1)+5) :=
  fill_ok v _ _ (fun i => (u.query.entry_ok u.budget false r i).1)
    (fun i => (u.query.entry_ok u.budget false r i).2)

end Spool

end
end FastLDMI.Gliding

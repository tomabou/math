import NR53.StrandQueryCost
import NR53.CueSource
import NR53.StrandViewCost
import NR53.StrandMakeCost
import NR53.Buckets
import NR53.CueSelect

/-! Two logarithmic order queries and two component queries suffice for one record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand
variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}

theorem paid_read (u : Paid F r Z T) (i : Paid F r K T)
    (h : Budget T) (l : ∀ j, ((Z j).1.2:ℝ) ≤ T j)
    (a : ∀ j, (access (Z j).1.1.1.1:ℝ) ≤ T j) :
    Paid F r (fun j => read (Z j) (K j)) T := by
  have y := u.fst.fst
  have j : Paid F r (fun t => other (Z t).1.1 (K t)) T :=
    (y.pair i).thenFixed (Fixed.left.snd.snd.get Fixed.right).fst h
  have w := (paid_when y i a).pair (paid_when y j a)
  have f := (paid_decide u i h l).pair (paid_decide u j h l)
  exact ((y.pair i).pair (w.pair f)).thenFixed (fixed_edits Fixed.left.fst
    Fixed.left.snd Fixed.right.fst.fst Fixed.right.fst.snd Fixed.right.snd.fst
    Fixed.right.snd.snd) h

/-! Extend equality on the actual input list to equality of the edit pool, with the cost of each record. -/
def collect (n : ℕ) (z : Display F) (d : Ids) :=
  Cue.fold n d (read z) d.1

theorem collect_eq (n : ℕ) (z : Display F) (v : Mem Cue.Item)
    (h : ∀ j, occurs d j → read z j = v j) : collect n z d = Cue.fold n d v d.1 := by
  unfold collect
  suffices ∀ t, t ≤ d.1 → Cue.fold n d (read z) t = Cue.fold n d v t from this _ le_rfl
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro u
    change Cue.add (read z (d.2 k)) (Cue.fold n d (read z) k) =
      Cue.add (v (d.2 k)) (Cue.fold n d v k)
    rw [ih (by omega),h _ ⟨k,u,rfl⟩]

theorem paid_collect (n : Paid F r K T) (z : Paid F r Z T) (e : Paid F r D T)
    (h : Budget T) (g : Budget U) (v : ∀ i, ((Z i).1.2:ℝ) ≤ U i)
    (p : ∀ i, (access (Z i).1.1.1.1:ℝ) ≤ U i)
    (l : ∀ i, ((D i).1:ℝ)*U i ≤ T i) :
    Paid F r (fun i => collect (K i) (Z i) (D i)) T := by
  refine (z.pair (n.pair e)).seq ?_
  let y := fun i => (Z i,K i,D i)
  apply Tape.paid_fold (f:=fun i b j => Cue.add (read (Z i) j) b)
    h g Paid.input.snd.snd (Cue.fixed_empty Fixed.right.fst |>.paid y h) l
  let a := fun j : I × Cue.Pool × ℕ => (y j.1,j.2.1,j.2.2)
  have b : Budget (fun j : I × Cue.Pool × ℕ => U j.1) := fun j => g j.1
  have s := Paid.input (a:=a) (F:=F) (T:=fun j => U j.1)
  have m := paid_read s.fst.fst s.snd.snd b (fun j => v j.1) (fun j => p j.1)
  exact (m.pair s.snd.fst).thenFixed (Cue.fixed_add Fixed.left Fixed.right) b

/-! The row scan is performed once. The four component tallies only visit the emitted endpoints. -/
theorem paid_display {M : I → ℕ} (z : Paid F r A T) (w : Paid F r K T) (e : Paid F r D T)
    (m : Paid F r M T) (b : Paid F r B T)
    (h : Budget T) (g : Budget U) (v : ∀ i, (K i:ℝ) ≤ U i)
    (p : ∀ i, (access (A i).1.1:ℝ) ≤ U i)
    (l : ∀ i, (2:ℝ)*(D i).1*U i ≤ T i) (q : ∀ i, (M i:ℝ) ≤ T i) :
    Paid F r (fun i => display (A i) (K i) (D i) (M i) (B i)) T := by
  have a (i) : 0 ≤ U i := le_trans zero_le_one (g i)
  have d := paid_make z w e h g v (fun i => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (a i)) (l i)
    linarith [Nat.cast_nonneg (α:=ℝ) (D i).1])
  have c := (m.pair b).seq (Fixed.left.bucket (Fixed.left.snd.get Fixed.right)
    (.bit true) _ h q)
  apply paid_view z w d b c h g v p
  intro i
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (a i)) (l i)
  exact_mod_cast volume (A i) (K i) (D i)

/-! Select all relevant entries using the original event record and the index after the scan. -/
section
open NR53.Reserve.Bundle

abbrev Shape := ℕ × ℕ × ℕ × Mem ℕ
abbrev Source (F : Type) := Shape × Strip F × Alarm.Record × Index

def near (z : Source F) := (nearbyList z.1.1 z.2.2.1 z.2.2.2).1
def items (z : Source F) := Cue.restrictTo z.1.2.1 (near z)
def ready (z : Source F) := display z.2.1 z.1.2.2.1 (items z) z.1.1 z.1.2.2.2
def unitFee (z : Source F) := access z.2.1.1.1 + z.1.2.2.1 + 1
def mass (z : Source F) := z.2.2.1.1 + listCost z.2.2.2 (z.2.2.2 0).1 + 2*(near z).1 + 1
def bill (z : Source F) := z.1.1 + mass z * unitFee z
theorem room (z : Source F) : mass z ≤ bill z :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)

theorem funded (F : Type) [Field F] [DecidableEq F] :
    Budget (fun z : Source F => (bill z:ℝ)) := by
  intro z
  change (1:ℝ) ≤ (bill z:ℝ)
  exact_mod_cast (show 1 ≤ bill z from Nat.le_trans (Nat.succ_pos _) (room z))

theorem paid_items (F : Type) [Field F] [DecidableEq F] :
    Paid F id items (fun z : Source F => (bill z:ℝ)) := by
  have h := funded F
  have a := Paid.input (F:=F) (a:=id (α:=Source F)) (T:=fun z => (bill z:ℝ))
  have b := paid_nearby a.fst.fst a.snd.snd.fst a.snd.snd.snd h
    (fun z => Nat.cast_le.mpr (le_trans (by dsimp only [id,mass];omega) (room z)))
    (fun z => Nat.cast_le.mpr (le_trans (by dsimp only [id,mass];omega) (room z)))
  exact Cue.paid_restrict (D:=near) h a.fst.snd.fst b.fst
    (fun z => Nat.cast_le.mpr (le_trans (by unfold mass;omega) (room z)))

end

/-! Produce the edit pool from a strip without a next-state map. -/
theorem fee_ge (F : Type) [Field F] [DecidableEq F] :
    Budget (fun z : Source F => (unitFee z:ℝ)) := by
  intro z
  change (1:ℝ) ≤ (unitFee z:ℝ)
  exact_mod_cast (show 1 ≤ unitFee z from Nat.succ_pos _)

theorem two_items (z : Source F) : (2:ℝ)*(items z).1*(unitFee z:ℝ) ≤ bill z := by
  have b : 2*(items z).1 ≤ mass z := by
    unfold items mass
    have r := Cue.restrict_size z.1.2.1 (near z)
    omega
  exact_mod_cast (Nat.mul_le_mul_right (unitFee z) b).trans (Nat.le_add_left _ z.1.1)

abbrev Payload (F : Type) := Display F × Cue.Pool
def payload (z : Source F) : Payload F := (ready z,collect z.1.2.1 (ready z) (items z))

theorem paid_payload (F : Type) [Field F] [DecidableEq F] :
    Paid F id payload (fun z : Source F => (bill z:ℝ)) := by
  have h := funded F
  have g := fee_ge F
  have a := Paid.input (F:=F) (a:=id (α:=Source F)) (T:=fun z => (bill z:ℝ))
  have r (z : Source F) : (z.1.2.2.1:ℝ) ≤ unitFee z :=
    Nat.cast_le.mpr (by unfold unitFee;omega)
  have p (z : Source F) : (access z.2.1.1.1:ℝ) ≤ unitFee z :=
    Nat.cast_le.mpr (by unfold unitFee;omega)
  have d := paid_display a.snd.fst a.fst.snd.snd.fst (paid_items F) a.fst.fst
    a.fst.snd.snd.snd h g r p two_items (fun i => Nat.cast_le.mpr (Nat.le_add_right ..))
  refine d.pair ?_
  apply paid_collect a.fst.snd.fst d (paid_items F) h g r p
  intro i
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (two_items i)
  linarith [Nat.cast_nonneg (α:=ℝ) (items i).1]

/-! A single code with the reset data as its only input computes the replay instructions. -/
def send (z : Source F) (b : Cue.Pool) : Log.Renew.Tasks :=
  Log.Renew.tasks z.2.1.1.1 z.1.2.1 z.1.1 z.2.1.1.2 b.2.2.2 b.1 b.2.1

def route (z : Source F) := send z (collect z.1.2.1 (ready z) (items z))

theorem fixed_send : Fixed F (fun z : Source F × Cue.Pool => send z.1 z.2) := by
  have v := Fixed.var (F:=F) (X:=Source F × Cue.Pool)
  have a := v.fst.snd.fst.fst
  have h := v.fst.fst.fst.pair v.snd.snd.snd.snd
  have x := (v.fst.fst.snd.fst.pair a.snd).pair
    ((a.fst.pair ((Fixed.bit false).pair h)).pair v.snd.fst)
  exact x.pair ((a.fst.pair ((Fixed.bit true).pair h)).pair v.snd.snd.fst)

theorem route_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Source F) (Log.Renew.Tasks × Payload F)) (K : ℕ), ∀ z,
      (p.run z).1 = (route z,payload z) ∧ (p.run z).2 ≤ K*bill z := by
  have a := Paid.input (F:=F) (a:=id (α:=Source F)) (T:=fun z => (bill z:ℝ))
  have v := Fixed.var (F:=F) (X:=Source F × Payload F)
  have u := (v.fst.pair v.snd.snd).seq fixed_send
  obtain ⟨p,K,b⟩ := (a.pair (paid_payload F)).thenFixed (u.pair v.snd) (funded F)
  exact ⟨p,K,fun z => ⟨(b z).1,by exact_mod_cast
    (show ((p.run z).2:ℝ) ≤ K*(bill z:ℝ) from (b z).2)⟩⟩

end NR53.Reserve.Strand

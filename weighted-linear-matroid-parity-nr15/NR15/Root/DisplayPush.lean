import NR15.Root.DisplayWrite

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {places : ℕ → Gate.Place} {labels : ℕ → Card F}

def grow (B : Gate.Board) (n : ℕ) (a : ℕ → Gate.Place) :=
  Gate.board (Gate.extent B+n) (Gate.sources B)
    (write (Gate.active B) (Gate.extent B) n fun _ => true)
    (write B.2.2 (Gate.extent B) n a)

def push (B : Gate.Board) (Y : Cards F) (n : ℕ)
    (a : ℕ → Gate.Place) (y : ℕ → Card F) :=
  (grow B n a,write Y (Gate.extent B) n y)

theorem quick_push {X : Type} {B : X → Gate.Board} {Y : X → Cards F} {n : X → ℕ}
    {a : X → ℕ → Gate.Place} {y : X → ℕ → Card F}
    (b : Fixed F B) (p : Fixed F Y) (d : Fixed F n)
    (u : Fixed F (fun x : X × ℕ => a x.1 x.2)) (g : Fixed F (fun x : X × ℕ => y x.1 x.2)) :
    Quick F n (fun x => push (B x) (Y x) (n x) (a x) (y x)) := by
  have e : Fixed F (fun x => Gate.extent (B x)) := b.fst.fst
  have z : Fixed F (fun x => Gate.extent (B x) + n x) :=
    (e.pair d).seq (show Fixed F (fun x : ℕ × ℕ => x.1 + x.2) by circuit)
  exact Quick.pair (Quick.pair (Quick.fixed _ (z.pair b.fst.snd))
    (Quick.pair (quick_write b.snd.fst e d (show Fixed F (fun _ : X × ℕ => true) by circuit))
      (quick_write b.snd.snd e d u))) (quick_write p e d g)

def zone (B : Gate.Board) (n : ℕ) : Finset ℕ := Ico (Gate.extent B) (Gate.extent B+n)
@[simp] theorem in_zone : i ∈ zone B n ↔ Gate.extent B ≤ i ∧ i < Gate.extent B+n :=
  mem_Ico

@[simp] theorem extent_grow : Gate.extent (grow B n places) = Gate.extent B+n := rfl
@[simp] theorem sources_grow : Gate.sources (grow B n places) = Gate.sources B := rfl

theorem rows_grow : Gate.rows (grow B n places) = Gate.rows B ∪ zone B n := by
  ext i
  rw [mem_union,Gate.row,Gate.row,extent_grow,in_zone]
  change i < Gate.extent B+n ∧ write (Gate.active B) (Gate.extent B) n (fun _ => true) i = true ↔ _
  rw [write_at]
  by_cases p : i < Gate.extent B
  · simp [p,p.not_ge,p.trans_le (Nat.le_add_right _ _)]
  have q := le_of_not_gt p
  by_cases g : i < Gate.extent B+n <;> simp [p,q,g]

theorem grow_old (u : i ∈ Gate.rows B) : (grow B n places).2.2 i = B.2.2 i :=
  write_before (Gate.row.mp u).1

theorem grow_new (u : i ∈ zone B n) : (grow B n places).2.2 i = places i :=
  write_in (in_zone.mp u)

theorem data_new (u : i ∈ zone B n) : (push B Y n places labels).2 i = labels i :=
  write_in (in_zone.mp u)

theorem cols_grow (h : Gate.sources B ≤ Gate.extent B) :
    Gate.cols (grow B n places) = Gate.cols B ∪ zone B n := by
  ext i
  rw [mem_union,Gate.col,Gate.col,sources_grow,rows_grow,mem_union]
  constructor
  · rintro ⟨u|u,d⟩
    · exact .inl ⟨u,d⟩
    exact .inr u
  rintro (⟨u,d⟩|u)
  · exact ⟨.inl u,d⟩
  exact ⟨.inr u,h.trans (in_zone.mp u).1⟩

end NR15.Root.Display

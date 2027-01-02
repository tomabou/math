import NR15.Stairs.Birth
import NR15.Run.Compile
set_option autoImplicit false
noncomputable section

namespace NR15.Stairs.Pitch
open NR53

abbrev Key := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Mem ℕ × ℕ

def key (h : Pitch) : Key := (h.N,h.H,h.a,h.P,h.L,h.d,h.M,h.rows)

def ofKey (x : Key) : Pitch :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2⟩

@[simp] theorem key_ofKey (x : Key) : (ofKey x).key = x := rfl
@[simp] theorem ofKey_key (h : Pitch) : ofKey h.key = h := rfl

variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {hs : ι → Pitch} {is : ι → ℕ}

theorem fixed_b : Fixed F (fun x : Key => (ofKey x).b) := by
  dsimp only [b,ofKey]
  circuit

theorem fixed_far : Fixed F (fun x : Key × ℕ => (ofKey x.1).far x.2) := by
  dsimp only [far,ofKey]
  circuit

theorem fixed_near : Fixed F (fun x : Key × ℕ => (ofKey x.1).near x.2) := by
  dsimp only [near,ofKey]
  circuit

theorem fixed_width : Fixed F (fun x : Key × ℕ => (ofKey x.1).width x.2) := by
  dsimp only [width,ofKey]
  circuit

theorem fixed_width_next : Fixed F (fun x : Key × ℕ => (ofKey x.1).width (x.2+1)) := by
  dsimp only [width,ofKey]
  circuit

theorem powered (P i : ℕ) :
    scan 1 (fun _ x => P*x) i = P^i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [scan,ih,pow_succ']

theorem paid_height (hs : ι → Pitch) (b : Budget T) (size : ∀ i, (is i:ℝ) ≤ T i) :
    Paid F (fun i => ((hs i).key,is i)) (fun i => (hs i).height (is i)) T := by
  let X := fun i => ((hs i).key,is i)
  have v := Fixed.var (F:=F) (X:=Key × ℕ)
  have p := Fixed.var (F:=F) (X:=((Key × ℕ) × ℕ) × ℕ)
  have a : Paid F X (fun i => (hs i).P ^ is i) T :=
    (v.snd.payScan (.num 1) (p.fst.fst.fst.snd.snd.snd.fst.times p.snd) X b size).congr
      (fun _ => powered _ _)
  have q : Fixed F (fun x : (Key × ℕ) × ℕ =>
      if x.1.2 = 0 then 0 else 64*(ofKey x.1.1).L*x.2) := by
    dsimp only [ofKey]
    circuit
  refine ((Paid.input.pair a).thenFixed q b).congr (fun i => ?_)
  change (if is i = 0 then 0 else 64*(hs i).L*((hs i).P ^ is i)) = _
  cases is i <;> simp [height]

end NR15.Stairs.Pitch


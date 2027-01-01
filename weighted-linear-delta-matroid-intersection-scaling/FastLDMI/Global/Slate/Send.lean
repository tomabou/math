import FastLDMI.Global.Slate.Emit

/-! # Delivering only the right operands on side labels -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Slate
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Depot.Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}

    {R₀ R₁ : Register V W K} {p : Plan V W K}
    {S : Finset ℕ} {raw : W → V} {X' : Matrix W V K}


def send (A : Matrix W W K) (p : Plan V W K) := do
  let w ← ref p.sheet
  let l ← ref w.side
  let g ← ref w.live
  let r ← roll l (fun i => do
    let t ← Pulse.read g i
    Pulse.read A t) [] Pulse.cons
  Pulse.join p r

theorem sent (A : Matrix W W K) (p : Plan V W K) :
    (send A p).val = (p,p.sheet.side.map (fun i => A (p.sheet.live i))) := by
  simp only [send,bind_val,ref_val,roll_val,Pulse.read,Pulse.cons,Pulse.join]
  congr 1
  generalize p.sheet.side = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons,List.map_cons,ih]

theorem sent_time (A : Matrix W W K) (p : Plan V W K) :
    (send A p).time ≤ 14+p.sheet.side.length*18 := by
  have z := roll_le (n:=7) (m:=5) p.sheet.side
    (p:=fun i => do
      let t ← Pulse.read p.sheet.live i
      Pulse.read A t) [] Pulse.cons (fun _ => le_rfl) (fun _ _ => le_rfl)
  simp only [send,bind_time,ref_time,ref_val,Pulse.join];omega

theorem send_ok (a : Prepared v γ d C h x φ l₀ p)
    (P : Input V K) (X' : Matrix W V K) :
    (send (Tape.table X' P.mat)ᵀ p).Ensures (· = packet d P X' p)
      (14+(C.card-(part C x.m p.child).card)*18) := by
  rw [← a.width]
  refine ⟨?_,sent_time ..⟩
  rw [sent,a.data.live];rfl

open Delivery

theorem advance_side {l : Pack W K} {i : W} {A : Matrix V V K}
    (r : ∀ t ∈ l, Tape.Linear t) (z : (result l X') i = X' i) :
    Feed.advance l ((Tape.table X' A).col i) =
    (Tape.table (result l X') A).col i := by
  rw [← Feed.result_col,Tape.table,Tape.table,Tape.contact r,Tape.contact r]
  ext j
  change (result l X' * A * X'ᵀ) j i = (result l X' * A * (result l X')ᵀ) j i
  simp only [mul_apply,transpose_apply,z]

theorem pass {l : Pack W K} (r : ∀ t ∈ l, Tape.Linear t)
    (z : ∀ i ∈ p.sheet.side, (result l X') (d.real (p.sheet.e i)) = X' (d.real (p.sheet.e i)))
    (P : Input V K) : Feed.point l (packet d P X' p) = packet d P (result l X') p := by
  simp only [Feed.point,packet,Clay.packets,List.map_map]
  congr 1
  exact List.map_congr_left fun i b => advance_side (A:=P.mat) r (z i b)

theorem size_packet (a : Prepared v γ d C h x φ l₀ p) (P : Input V K) (X' : Matrix W V K) :
    (packet d P X' p).2.length = C.card - (part C x.m p.child).card := by
  simp [packet,Clay.packets,a.width]

end
end FastLDMI.Global.Slate
